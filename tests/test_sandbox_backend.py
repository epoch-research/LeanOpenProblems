"""Tasks pick the sandbox config native to where they load: chart values in a
Hawk runner, compose elsewhere. Fast, no docker."""

from pathlib import Path

import pytest
import yaml

import apn.task
from apn.dataset import ERDOS_DIR, fc_commit
from apn.task import get_sandbox_config, resolve_sandbox_backend


@pytest.fixture(autouse=True)
def sandbox_files_dir(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(apn.task, "SANDBOX_FILES_DIR", tmp_path)


def test_defaults_to_docker_outside_hawk(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("HAWK_JOB_ID", raising=False)
    assert resolve_sandbox_backend(None) == "docker"


def test_defaults_to_k8s_in_hawk_runner(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("HAWK_JOB_ID", "bloom68-alv3junt54xqrybd")
    assert resolve_sandbox_backend(None) == "k8s"


def test_explicit_backend_wins(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("HAWK_JOB_ID", "bloom68-alv3junt54xqrybd")
    assert resolve_sandbox_backend("docker") == "docker"


def test_hawk_default_carries_values_only_settings(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The settings Hawk's compose conversion would drop reach the pods."""
    monkeypatch.setenv("HAWK_JOB_ID", "bloom68-alv3junt54xqrybd")
    backend, path = get_sandbox_config(fc_commit(ERDOS_DIR), literature=True, backend=None)
    assert backend == "k8s"
    assert Path(path).name == "values.yaml"
    services = yaml.safe_load(Path(path).read_text())["services"]
    for name in ("default", "comparator"):
        assert "ephemeral-storage" in services[name]["resources"]["requests"]
    assert services["comparator"]["runtimeClassName"] == "CLUSTER_DEFAULT"


def test_erdos_swarm_takes_each_sandbox_kind_memory(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """owl sizes each sandbox's machine from its compose `mem_limit`."""
    monkeypatch.delenv("HAWK_JOB_ID", raising=False)
    task = apn.task.apn_erdos(
        swarm_size=2, agent_memory_gib=31, comparator_memory_gib=7
    )
    services = yaml.safe_load(Path(task.sandbox.config).read_text())["services"]
    assert {name: service["mem_limit"] for name, service in services.items()} == {
        "prover-1": "31g",
        "comparator-prover-1": "7g",
        "prover-2": "31g",
        "comparator-prover-2": "7g",
    }
