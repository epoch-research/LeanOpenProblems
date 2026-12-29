"""Tests for the agent's bash wrapper and prompt rendering."""

from __future__ import annotations

import pytest
from inspect_ai.util import ExecResult

import apn.tools as tools_mod
from apn.layout import ENTRY_PATH
from apn.prompts import (
    EXPERIMENTER_NOTE,
    EXPERIMENTER_NOTE_V2,
    EXPERIMENTER_NOTE_V3,
    RESOURCES_ADVICE,
    SOLVABLE_HINT_ADVICE,
    user_prompt,
)
from apn.tools import bash

# The solver passes the absolute entry-module path (Submission/Spec.lean).
PROOF_PATH = ENTRY_PATH
# Any registered FC util module works here; the prompt renders it verbatim.
UTIL_MODULE = "FormalConjectures.Util.ProblemImports"


def test_user_prompt_references_path() -> None:
    rendered = user_prompt(PROOF_PATH, token_limit=None, literature=False, util_module=UTIL_MODULE)
    assert PROOF_PATH in rendered


def test_user_prompt_mentions_environment_tools() -> None:
    # Sentinel tools from each layer of the agent image's compute stack: the
    # lean layer (loogle), the conda env (sage, z3, clingo), the pip layer
    # (pyscipopt), the source-built/release solvers (kissat, vampire), the
    # julia stack (Oscar), Walnut's location, the note that Sage code runs
    # under the `sage` launcher rather than `python3`, and the docs location.
    rendered = user_prompt(PROOF_PATH, token_limit=None, literature=False, util_module=UTIL_MODULE)
    assert "Lean 4" in rendered
    assert "loogle" in rendered
    assert "sage" in rendered
    assert "z3" in rendered
    assert "clingo" in rendered
    assert "pyscipopt" in rendered
    assert "kissat" in rendered
    assert "vampire" in rendered
    assert "OSCAR" in rendered
    assert "/opt/walnut" in rendered
    assert "sage -c" in rendered
    assert "does not include Sage" in rendered
    assert "/usr/local/share/doc" in rendered
    # The pantograph toolchain is gone from the image; the prompt must not
    # advertise it.
    assert "pantograph" not in rendered.lower()
    # Statement-integrity rule must still be present (it's the one substantive
    # constraint the agent gets from the prompt rather than from the verifier).
    assert "statement" in rendered


def test_user_prompt_describes_multi_file_submission() -> None:
    # The submission is the Submission/ module tree: the prompt names the entry
    # module and what the checker stages (the regular `.lean` files;
    # apn.checker.module_path). The former single-file rule is gone.
    rendered = user_prompt(PROOF_PATH, token_limit=None, literature=False, util_module=UTIL_MODULE)
    assert "Submission.Spec" in rendered
    assert "regular `.lean` files under that directory" in rendered
    assert "single file" not in rendered


def test_user_prompt_explains_disproof_convention() -> None:
    # Under the fill-one-sorry contract (comparator-migration-plan.md §4) the
    # agent must know the file already states both the conjecture and its
    # `.disproof` negation, that it fills exactly one `sorry`, and that a
    # disproof's proof must not reference the original theorem.
    rendered = user_prompt(PROOF_PATH, token_limit=None, literature=False, util_module=UTIL_MODULE)
    assert "disprove" in rendered.lower()
    assert ".disproof" in rendered
    assert "sorry" in rendered
    # The old negateExpr contract must be gone -- the agent keeps the file's own
    # type_of% line rather than restating a negation.
    assert "negateExpr" not in rendered
    assert "prepending" not in rendered


def test_user_prompt_mentions_prove_or_disprove() -> None:
    rendered = user_prompt(PROOF_PATH, token_limit=None, literature=False, util_module=UTIL_MODULE)
    assert "disproof" in rendered
    assert "Settle" in rendered


def test_user_prompt_does_not_state_time_budget() -> None:
    # Per the tool-only design: the time budget is discoverable via the
    # `resources` tool, never stated as a number in the prompt.
    rendered = user_prompt(PROOF_PATH, token_limit=1_000_000, literature=False, util_module=UTIL_MODULE)
    assert "36 hours" not in rendered
    assert "129,600" not in rendered
    assert "working time" not in rendered.lower()


def test_user_prompt_names_the_util_module() -> None:
    # The import-integrity rule must name the dataset pin's actual util module
    # (it differs across FC layouts), not a hardcoded one.
    rendered = user_prompt(
        PROOF_PATH, token_limit=None, literature=False, util_module="FormalConjecturesUtil"
    )
    assert "`FormalConjecturesUtil` import" in rendered
    assert "FormalConjectures.Util.ProblemImports" not in rendered


def test_user_prompt_literature_note_gated() -> None:
    # The /corpus note is included only on literature runs, so a closed-book
    # agent (whose image has no /corpus) is never told about a corpus it lacks.
    assert "/corpus" not in user_prompt(PROOF_PATH, token_limit=None, literature=False, util_module=UTIL_MODULE)
    assert "/corpus" in user_prompt(PROOF_PATH, token_limit=None, literature=True, util_module=UTIL_MODULE)


def test_user_prompt_solvable_hint_variant_replaces_resources_advice() -> None:
    standard = user_prompt(PROOF_PATH, token_limit=None, literature=True, util_module=UTIL_MODULE)
    variant = user_prompt(
        PROOF_PATH,
        token_limit=None,
        literature=True,
        util_module=UTIL_MODULE,
        prompt_variant="solvable_hint",
    )
    assert standard.endswith(RESOURCES_ADVICE + "\n")
    assert variant.endswith(SOLVABLE_HINT_ADVICE + "\n")
    assert variant.removesuffix(SOLVABLE_HINT_ADVICE + "\n") == standard.removesuffix(RESOURCES_ADVICE + "\n")


def test_user_prompt_experimenter_note_variant_appends_note_to_standard_prompt() -> None:
    standard = user_prompt(PROOF_PATH, token_limit=None, literature=True, util_module=UTIL_MODULE)
    variant = user_prompt(
        PROOF_PATH,
        token_limit=None,
        literature=True,
        util_module=UTIL_MODULE,
        prompt_variant="experimenter_note",
    )
    assert variant == standard + "\n" + EXPERIMENTER_NOTE + "\n"
    assert EXPERIMENTER_NOTE.startswith("Additional message: ")
    assert len(EXPERIMENTER_NOTE.split("\n\n")) == 3


def test_user_prompt_experimenter_note_v2_variant_appends_note_to_standard_prompt() -> None:
    standard = user_prompt(PROOF_PATH, token_limit=None, literature=True, util_module=UTIL_MODULE)
    variant = user_prompt(
        PROOF_PATH,
        token_limit=None,
        literature=True,
        util_module=UTIL_MODULE,
        prompt_variant="experimenter_note_v2",
    )
    assert variant == standard + "\n" + EXPERIMENTER_NOTE_V2 + "\n"
    assert EXPERIMENTER_NOTE_V2.startswith("Additional message: ")
    assert EXPERIMENTER_NOTE_V2 != EXPERIMENTER_NOTE
    assert len(EXPERIMENTER_NOTE_V2.split("\n\n")) == 6


def test_user_prompt_experimenter_note_v3_variant_appends_note_to_standard_prompt() -> None:
    standard = user_prompt(PROOF_PATH, token_limit=None, literature=True, util_module=UTIL_MODULE)
    variant = user_prompt(
        PROOF_PATH,
        token_limit=None,
        literature=True,
        util_module=UTIL_MODULE,
        prompt_variant="experimenter_note_v3",
    )
    assert variant == standard + "\n" + EXPERIMENTER_NOTE_V3 + "\n"


def test_user_prompt_rejects_unknown_variant() -> None:
    with pytest.raises(ValueError, match="Unknown prompt_variant 'typo'"):
        user_prompt(
            PROOF_PATH,
            token_limit=None,
            literature=False,
            util_module=UTIL_MODULE,
            prompt_variant="typo",  # type: ignore[arg-type]
        )


def _exec_result(returncode: int, stdout: str = "", stderr: str = "") -> ExecResult[str]:
    return ExecResult(
        success=returncode == 0, returncode=returncode, stdout=stdout, stderr=stderr
    )


class _FakeExecSandbox:
    """A sandbox stub that returns a fixed ExecResult from ``exec``."""

    def __init__(self, result: ExecResult[str]) -> None:
        self._result = result

    async def exec(self, *args: object, **kwargs: object) -> ExecResult[str]:
        return self._result


async def test_bash_tool_wraps_streams_in_xml_on_failure(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        tools_mod,
        "sandbox",
        lambda *a, **k: _FakeExecSandbox(
            _exec_result(127, stdout="partial\n", stderr="not found")
        ),
    )
    output = await bash()("missing-binary")
    assert isinstance(output, str)
    assert output == (
        "<stdout>partial\n</stdout>\n"
        "<stderr>not found</stderr>\n"
        "<returncode>127</returncode>"
    )


async def test_bash_tool_wraps_sigkill_in_xml(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        tools_mod,
        "sandbox",
        lambda *a, **k: _FakeExecSandbox(_exec_result(137)),
    )
    output = await bash()("hungry")
    assert isinstance(output, str)
    assert "<returncode>137</returncode>" in output
    assert "<stdout></stdout>" in output
    assert "<stderr></stderr>" in output


async def test_bash_tool_passes_through_normal_output(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(
        tools_mod,
        "sandbox",
        lambda *a, **k: _FakeExecSandbox(_exec_result(0, stdout="hello\n")),
    )
    output = await bash()("echo hello")
    assert isinstance(output, str)
    assert output == "hello\n"
    assert "<stdout>" not in output
