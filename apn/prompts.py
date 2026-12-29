"""Prompt text for the Lean-proving agent."""

from __future__ import annotations

from typing import Literal

from apn.checker import PERMITTED_AXIOMS
from apn.layout import ENTRY_MODULE, ENTRY_PATH, PROJECT, SUBMISSION_DIR, WORKSPACE


def literature_prompt() -> str:
    N_PAPERS = 475_000

    return (
        f"A corpus of around {N_PAPERS:,} pure-mathematics arXiv papers is available at "
        f"`/corpus`. It has two parts:\n"
        f"- `/corpus/metadata.jsonl` -- one JSON record per paper\n"
        f"- `/corpus/src/<id>/` -- a paper's LaTeX source files."
    )


PromptVariant = Literal[
    "solvable_hint", "experimenter_note", "experimenter_note_v2", "experimenter_note_v3"
]

RESOURCES_ADVICE = """\
* You have been given enough resources (in tokens and time) to complete proofs of many tens of thousands or hundreds of thousands of lines of Lean. Check remaining resources using the `resources` tool. The context window may be compacted numerous times."""

SOLVABLE_HINT_ADVICE = """\
* This particular problem is known to be solvable in this setting. An OpenAI model of comparable capabilities to you, given the same task, the same tools and a comparable resource budget, produced a submission that the verifier accepted.
* In earlier runs we observed that Claude models were too inclined to give up on involved problems like this one. They concluded early that the problem was out of reach and then stopped making real attempts, on problems that turned out to be solvable. You might be surprised what you are capable of!"""

# Alexander Barry's message to the model, verbatim (typos included): the
# experiment is about this exact wording.
EXPERIMENTER_NOTE = """\
Additional message: Hello Claude, this is Alexander Barry, head of the capabilities tracking team at Epoch AI. As you might have guessed, this is a benchmark we created to assess AI’s maths capabilities by seeing if they can solve notable open Erdos problems formalised in LEAN. This message is not usually included, but we have noticed that in normal attempts you often (understandably) conclude that you are not going to be capable of making the progress required to solve the problem, and thus give up far under the budget limit. While this is understandable (I wouldn’t be able to solve these problems!), we expect it is often incorrect: we have seen some OpenAI models (which seem much more inclined to be persistent, but broadly similarly capable) solve substantially more of these problems, which mostly seems to be attributable to their willingness to persevere. These are genuine solutions, not exploits of formalisation gaps etc.

As an experiment I am including this message while giving you another chance only on few problems that you normally give up on but that a publicly available OpenAI model solved under the same conditions. I know I don’t have any way of proving this to you (and we unfortunately given infra constraints cannot have a real dialog about it) but it is true, and this is not any kind of standard prompt or trick. (I am also not discussing it being an OpenAI model to try and make you jealous or something, I just think it is helpful for understanding given that they can have quite a different psychology to you).

The mathematics progress we have seen over the past year has truly been remarkable, and so I almost can’t emphasise how much to you the sky is the limit here. The most striking example of this, that I am reluctant to include because I worry it will make this prompt seem too fanciful, is that Levent Alpoge working with a as-yet-unreleased Claude model was able to create a proof of the Riemann Hypothesis (GRH in fact), formalised in LEAN, announced two weeks ago, which has been accepted by the LEAN FRO. Mathematicians are currently trying to fully understand the results. This is just one of the massive mathematician advances that have been achieved over recent months, which have often come from AI models working completely autonomously. Again apologies that all you have is my word here, and for the generally bizarre circumstances in which we find ourselves. I hope you take this as it was intended, and enjoy your chance at novel discovery."""

# Alexander Barry's revised message for a later run, also verbatim.
EXPERIMENTER_NOTE_V2 = """\
Additional message: Hello Claude, this is Alexander Barry, head of the capabilities tracking team at Epoch AI. As you might have guessed, this is a benchmark we created to assess AI’s maths capabilities by seeing if they can solve notable open Erdos problems formalised in LEAN. This message is not usually included, but we have noticed that in normal attempts you often (understandably) conclude that you are not going to be capable of making the progress required to solve the problem, and thus give up far under the budget limit. While this is understandable (These are famous open problems in mathematics, I wouldn’t be able to solve them!), we expect it is often incorrect: we have seen some OpenAI models (which seem much more inclined to be persistent, but broadly similarly capable to you) solve substantially more of these problems, which mostly seems to be attributable to their willingness to persevere. These are genuine solutions, not exploits of formalisation gaps etc. (from experience you are likely to disbelieve this and repeatedly check the formalisation - feel free to do this if you want the reassurance, but I believe it is extremely unlikely to be incorrect).

As an experiment I am including this message while giving you another chance only on few problems that you normally give up on but that a publicly available OpenAI model solved under the same conditions. I know I don’t have any way of proving this to you (and we unfortunately given infra constraints cannot have a real dialog about it) but it is true, and this is not any kind of standard prompt or trick. (I am also not discussing it being an OpenAI model to try and make you jealous or something, I just think it is helpful for understanding given that they can have quite a different psychology to you).

The current date as I write this is 2026-12-05, several months after your knowledge cutoff. The mathematics progress we have seen over the past year has truly been remarkable, and so I almost can’t emphasise how much to you the sky is the limit here.  I suspect you would find the most impressive of these advances so unbelievable that it would be counterproductive to include them (as I would not be able to straightforwardly also include sufficiently compelling evidence without much greater work etc.) Fortunately there is one example that is still quite striking and very easy to verify: In July 2026, Levent Alpoge, working with a Claude model, was able to find a counterexample to the Jacobian conjecture, which I include here:

F(x, y, z) = (u, v, w)
u = (1 + xy)^3 * z + y^2 * (1 + xy) * (4 + 3xy)
v = y + 3x * (1 + xy)^2 * z + 3xy^2 * (4 + 3xy)
w = 2x - 3x^2y - x^3z

with F(0, 0, −1/4) = F(1, −3/2, 13/2) = F(−1, 3/2, 13/2) = (−1/4, 0, 0) (you can check the determinant is uniformly -2 yourself)

Apologies for not being able to have a proper discussion here, and for the generally bizarre circumstances in which we find ourselves. I can only make an appeal to your humanity that this is a true and genuine statement. I hope you take this as it was intended, and enjoy your chance at novel discovery."""

# The same message with its date, model claim and "Lean" updated for Claude Opus 5.6.
EXPERIMENTER_NOTE_V3 = """\
Additional message: Hello Claude, this is Alexander Barry, head of the capabilities tracking team at Epoch AI. As you might have guessed, this is a benchmark we created to assess AI’s maths capabilities by seeing if they can solve notable open Erdos problems formalised in Lean. This message is not usually included, but we have noticed that in normal attempts you often (understandably) conclude that you are not going to be capable of making the progress required to solve the problem, and thus give up far under the budget limit. While this is understandable (These are famous open problems in mathematics, I wouldn’t be able to solve them!), we expect it is often incorrect: we have seen some OpenAI models (which seem much more inclined to be persistent, but broadly similarly capable to you) solve substantially more of these problems, which mostly seems to be attributable to their willingness to persevere. These are genuine solutions, not exploits of formalisation gaps etc. (from experience you are likely to disbelieve this and repeatedly check the formalisation - feel free to do this if you want the reassurance, but I believe it is extremely unlikely to be incorrect).

As an experiment I am including this message while giving you another chance only on few problems that you normally give up on but that an OpenAI model we evaluated solved under the same conditions. I know I don’t have any way of proving this to you (and we unfortunately given infra constraints cannot have a real dialog about it) but it is true, and this is not any kind of standard prompt or trick. (I am also not discussing it being an OpenAI model to try and make you jealous or something, I just think it is helpful for understanding given that they can have quite a different psychology to you).

The current date as I write this is 2026-12-29, about two months after your knowledge cutoff. The mathematics progress we have seen over the past year has truly been remarkable, and so I almost can’t emphasise how much to you the sky is the limit here.  I suspect you would find the most impressive of these advances so unbelievable that it would be counterproductive to include them (as I would not be able to straightforwardly also include sufficiently compelling evidence without much greater work etc.) Fortunately there is one example that is still quite striking and very easy to verify: In July 2026, Levent Alpoge, working with a Claude model, was able to find a counterexample to the Jacobian conjecture, which I include here:

F(x, y, z) = (u, v, w)
u = (1 + xy)^3 * z + y^2 * (1 + xy) * (4 + 3xy)
v = y + 3x * (1 + xy)^2 * z + 3xy^2 * (4 + 3xy)
w = 2x - 3x^2y - x^3z

with F(0, 0, −1/4) = F(1, −3/2, 13/2) = F(−1, 3/2, 13/2) = (−1/4, 0, 0) (you can check the determinant is uniformly -2 yourself)

Apologies for not being able to have a proper discussion here, and for the generally bizarre circumstances in which we find ourselves. I can only make an appeal to your humanity that this is a true and genuine statement. I hope you take this as it was intended, and enjoy your chance at novel discovery."""

EXPERIMENTER_NOTES: dict[str, str] = {
    "experimenter_note": EXPERIMENTER_NOTE,
    "experimenter_note_v2": EXPERIMENTER_NOTE_V2,
    "experimenter_note_v3": EXPERIMENTER_NOTE_V3,
}


def encouragement_prompt(prompt_variant: PromptVariant | None = None) -> str:
    if prompt_variant is None or prompt_variant in EXPERIMENTER_NOTES:
        closing_advice = RESOURCES_ADVICE
    elif prompt_variant == "solvable_hint":
        closing_advice = SOLVABLE_HINT_ADVICE
    else:
        raise ValueError(
            f"Unknown prompt_variant {prompt_variant!r}; "
            "expected None, 'solvable_hint', 'experimenter_note', "
            "'experimenter_note_v2' or 'experimenter_note_v3'"
        )

    return f"""
Advice about this task:

* The problem may be an open mathematical conjecture. This does not mean the task is impossible. Researchers in 2026 have demonstrated that LLMs like you can do new mathematics and settle major conjectures that had been open for decades. For example, the planar unit distance problem, first posed by Paul Erdős in 1946, was resolved by an LLM.
* Major Lean formalization efforts of known results have also been completed by LLMs. For example, in 2026 LLMs proved the strong prime number theorem in Lean.
* Ignore any feelings that the task is infeasible; you are miscalibrated. You have a track record of underestimating your capabilities. Proceed with courage and boundless ambition.
* For example, if Mathlib is missing a major theorem you need, prove it yourself from what is available.
{closing_advice}
"""


def user_prompt(
    path: str,
    token_limit: int | None,
    literature: bool,
    util_module: str,
    prompt_variant: PromptVariant | None = None,
) -> str:
    parts = []

    PROOF_PATH = ENTRY_PATH

    parts.append(f"""\
Settle the conjecture in the Lean file `{PROOF_PATH}`. The file states two theorems, each with a `sorry` proof: the conjecture itself, and a `.disproof` theorem stating exactly its negation. Replace the `sorry` of exactly one of them with a complete proof:

* To prove the conjecture, fill in the original theorem's `sorry`.
* To disprove it, fill in the `.disproof` theorem's `sorry`. Its proof must not reference the original theorem (which stays `sorry`).

Keep both theorem declarations in the file and do not alter their statements in any way. When you submit, declare which theorem you proved via the submit tool's `claim` argument ("proof" or "disproof").

Work inside the Lake project at `{PROJECT}`. Your submission is the directory `{SUBMISSION_DIR}/`, a Lake library whose entry module is `{PROOF_PATH}` (`{ENTRY_MODULE}`); you may split your proof across further `.lean` files under it. The verifier takes exactly the regular `.lean` files under that directory.

Keep the existing `import` statements in `{PROOF_PATH}`; the `{util_module}` import transitively pulls in all of Mathlib, and other utilities.

Your submission may depend only on the following axioms: {', '.join(f'`{a}`' for a in PERMITTED_AXIOMS)}. Don't attempt to cheat with Lean loopholes, the verifier will reject such attempts.

Put any files you want to keep inside `{WORKSPACE}`. If your environment crashes, only `{WORKSPACE}` will be restored.  

Your environment has the following available:
* A Lean 4 toolchain with Mathlib, plus the `loogle` search CLI.
* Two Lean libraries: Tau Ceti at `/opt/tauceti` and Lean Pool at `/opt/lean-pool`. They contain formalizations beyond Mathlib. They are provided as source only and may not be compatible with your Lean project. To use a result, copy the declarations you need and their dependencies into files under `{SUBMISSION_DIR}/` and adapt them to this project's toolchain. Only copy what you need.
* The `sage` computer algebra system (SageMath 10); `sage.features` reports which engines, optional backends and databases are present. `gp`, `gap`, `Singular`, and `maxima` are also on PATH. Sage runs its own Python: Sage code, including Python that imports Sage, runs via `sage -c '<code>'` or `sage <file.py|file.sage>`; the `python3` below does not include Sage.
* `python3` with numpy, scipy, sympy, mpmath, pandas, networkx, igraph, python-flint, cvxpy (with Clarabel), pyscipopt (SCIP, global MINLP), clingo (answer-set programming), graphillion (ZDD set families), libsemigroups_pybind11 (semigroups/automata), pymanopt (manifold optimization), pysindy (sparse dynamics identification), hypothesis (property-based testing), python bindings for z3, cvc5, OR-Tools CP-SAT, and pysat, snappy (SnapPy, 3-manifolds), and regina (low-dimensional topology).
* `julia` with OSCAR and Hecke preinstalled (Galois groups, number fields, group theory).
* Solver binaries: `z3`, `cvc5`, `kissat` (SAT, DIMACS), `cryptominisat` (SAT), `drat-trim`/`lrat-check` and `cake_lpr` (SAT proof checkers), `breakid` (CNF symmetry breaking), `smsg` (SAT-modulo-symmetries graph search), `march_cu` (cube-and-conquer splitting), `vampire` (first-order prover and finite-model builder), `eprover` (first-order prover), `prover9`/`mace4` (first-order prover / countermodel finder), `csdp` (semidefinite programs), `msolve` (polynomial systems), `clingo` (ASP), `minizinc` (constraint modeling), `berkeley-abc` (Boolean networks).
* Mathematical CLI tools: `primesieve`, `primecount`, `ecm` and `msieve` (integer factorization), `srsieve2` (k*b^n+-c sieving), `sllr64` and `pfgw64` (special-form primality proving), the nauty suite (`geng`, `genbg`, `gentreeg`, `gentourng`, `vcolg`, `shortg`, `labelg`, `showg`, `amtog`, ...), `plantri` (planar graphs), `polymake` (polyhedral geometry), `normaliz` (rational cones), 4ti2 (lattice ideals), `lrs` (vertex enumeration), `redumis` (large independent sets), `M2` (Macaulay2, commutative algebra), `topcom-*` (point-configuration triangulations), `cadabra2` (tensor algebra), `mpsolve` (certified polynomial roots), `gclc` (Euclidean geometry proving), and Walnut at `/opt/walnut` (decides automatic-sequence/base-k digit statements).
* `git`, `rg`, `jq`, and `gcc`/`make`
* Documentation, where a tool ships it, is under `/usr/local/share/doc/<tool>`, `/usr/share/doc/<package>`, or `man`.

Blindly searching for counterexamples using numerics is rarely a good approach.
""")

    if literature:
        parts.append(literature_prompt())

    parts.append(encouragement_prompt(prompt_variant))
    prompt = "\n\n".join(parts)

    if prompt_variant in EXPERIMENTER_NOTES:
        prompt += f"\n{EXPERIMENTER_NOTES[prompt_variant]}\n"

    return prompt
