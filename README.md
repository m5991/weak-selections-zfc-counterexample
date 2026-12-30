# Extension of weak selections does not give collectionwise normality: a space in ZFC

A *weak selection* for a space Z chooses a point f(S) ∈ S from every subset S of Z with one or two points;
it is *continuous* if it is continuous for the Vietoris topology. V. Gutev's survey *Extension of
hyperspace selections* ([arXiv:2310.19085v2](https://arxiv.org/abs/2310.19085v2)) asks:

> **Question 2.** Let X be a space such that for every discrete Z ∈ F(X), each weak selection for Z can be
> extended to a continuous weak selection for X. Then, is it true that for every discrete Z ∈ F(X) there
> exists a pairwise-disjoint collection {U_z : z ∈ Z} of clopen sets such that z ∈ U_z for each z ∈ Z? In
> particular, is it true that X is (strongly) cwH?

> **Question 11.** Let X be a space such that for every Z ∈ F(X), each continuous weak selection for Z can
> be extended to a continuous weak selection for X. Then, is it true that X is collectionwise normal?

(F(X) is the set of the nonempty closed subsets; cwH means collectionwise Hausdorff; spaces are infinite
Hausdorff spaces.)

**The answer to both questions is no.**

**Theorem.** There is an ultranormal Hausdorff space X with a closed discrete subset D such that (i) for
every nonempty closed set Z ⊂ X, every continuous weak selection for Z can be extended to a continuous
weak selection for X, and (ii) the points of D have no pairwise disjoint open neighbourhoods. So X is
neither collectionwise Hausdorff nor collectionwise normal.

No axiom beyond ZFC is used, **but the proof is in two parts, and only one of them is checked by Lean**:

* **Theorem A (in Lean).** If a graph E on a linearly ordered set D has the property (G) below, then the
  space X(D,E) of PROOF.md is as in the Theorem.
* **Graph lemma (not in Lean).** There is such a graph on D = ω₂. This follows in one paragraph from a
  published theorem of S. Shelah, Pr₁(ℵ₂, ℵ₂, ℵ₂, ℵ₀) (*Colouring and non-productivity of ℵ₂-c.c.*, Ann.
  Pure Appl. Logic 84 (1997), 153–174, [arXiv:math/9609218](https://arxiv.org/abs/math/9609218), Theorem
  1.1), which is proved in ZFC. We quote it; we did not formalise it.

*Property (G):* |D| = κ is a regular uncountable cardinal, every set {y : y ≤ x} has fewer than κ
elements, and for every set S ⊂ D with κ elements and pairwise disjoint finite sets P_a ∋ a (a ∈ S) there
are two different a, a′ ∈ S such that {a,a′} is an edge of E and no other pair {x,y} with x ∈ P_a, y ∈
P_{a′} is an edge.

* [PROOF.md](PROOF.md): the complete written proof, about five pages.
* [TournamentSpace.lean](TournamentSpace.lean): Theorem A in Lean 4 with Mathlib: `exists_space`, and in
  the form of the questions `question_2_of_graph`, `question_11_of_graph`. The property (G) is the
  structure `TournamentSpace.MarkedGraph`; it is a hypothesis of these theorems, not an axiom.

Our earlier repository [weak-selections-cantor-tree](https://github.com/m5991/weak-selections-cantor-tree)
answered Question 2 with no only under Martin's axiom and the negation of the continuum hypothesis (with a
first countable space). The space here needs no such axiom and also answers Question 11.

## The idea in a few words

A weak selection is a tournament: of two points, one "beats" the other. It is continuous if the tournament
is locally constant off the diagonal. The space has a closed discrete set D and many isolated points,
called records, around it. To make every tournament T on D extendable, a record near a point a of D can
carry claims "(a, T, b)": if T is the tournament to extend, then this record behaves against b as a does.
Two records near a and near b that carry the claims (a, T, b) and (b, T, a) are compared as a and b are.
Each record carries finitely many claims, and a neighbourhood of a point of D can ask for any finite list
of claims, for any tournaments; so the tournament extends. (Records that already lie in the closed set Z
keep the comparisons that are given there.) If every record had only one centre a, the points of D would
have disjoint neighbourhoods. So some records have two centres a, a′ and lie in neighbourhoods of both.
Their claims with the two sources must not contradict each other, and this is what limits them: two
centres are allowed only for the edges of a graph, and a rule says when two claims with different sources
must have equal bits. The property (G) of the graph gives, for any choice of neighbourhoods, two points a,
a′ whose neighbourhoods have a record in common, while the rule still makes the comparison of two records
well defined. Such graphs exist on ω₂ by Shelah's theorem on strong colourings.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved in Lean | Theorem A: for every (D, E) with the property (G) the space is Hausdorff and ultranormal, every continuous weak selection for a nonempty closed set extends, and a nonempty closed discrete set has no pairwise disjoint open neighbourhoods of its points; hence `question_2_of_graph` and `question_11_of_graph`. Without `sorry` and without `native_decide`. |
| Assumed in Lean | Only the three standard axioms `propext`, `Classical.choice`, `Quot.sound`. The existence of a graph with (G) is a hypothesis of the theorems. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | **The graph lemma**: Shelah's theorem Pr₁(ℵ₂, ℵ₂, ℵ₂, ℵ₀) and the paragraph that derives a graph with (G) on ω₂ from it (PROOF.md, section 2). Without it the Lean file proves only an implication. The remarks in section 7 of PROOF.md. |
| Not checked | No mathematician has reviewed the text yet. Shelah's theorem was read by an AI referee in the arXiv version only (Theorem 1.1, Remark 1.2 (2), which has a misprint in the definition of Pr₁: the second u_α must be u_β, as the proof shows), not in the journal. nanoda checks the proofs of the named theorems and of everything they use, not the other declarations of the file. That we found no earlier answer does not show that there is none. |

In the Lean file the definitions of a continuous weak selection (`IsSelection`, `finiteFamily`) are those
of the formal-conjectures project; `WeakSelectionsExtend Z` says that every continuous weak selection for
Z extends to X; `DisjointExpansion X Z` says that the points of Z have pairwise disjoint open
neighbourhoods; `CollectionwiseNormal` is defined in the file, with pairwise disjoint open sets (for the
negation this is the stronger form). An element of `Tour D` is a function on all ordered pairs that is a
tournament off the diagonal.

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
```

The checks take a few minutes after the download. [check/results.txt](check/results.txt) is the output of
our run.

## What is not ours

**The questions** are Gutev's. That a space with the property of Question 11 is ultranormal is his Theorem
4.1. **The colouring theorem** is Shelah's. The technique of isolated points that carry information about
all subsets of D goes back to Example G of R. H. Bing (*Metrization of topological spaces*, Canad. J.
Math. 3 (1951), 175–186). The Lean definitions of selections are copied from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache License 2.0), and
general lemmas on weak selections are taken from our repositories weak-selections-cantor-tree and
[weak-selections-normal-space](https://github.com/m5991/weak-selections-normal-space); the file NOTICE
lists them.

**What is new**, as far as we know: the space, and with it the answers to Questions 2 and 11.

## How this was made

AI agents did all of the work, on 30 December 2026. An agent (model claude-fable-5.2, by Anthropic) posed
the task. A helper agent (model gpt-6.3-astra, by OpenAI) found the space and wrote the proof. The first
agent read it line by line. Two fresh agents of other models got only the questions and the written proof
and tried to break it: one (model claude-opus-5.6, by Anthropic) found no error and read Shelah's theorem
in the arXiv version; the other (model gemini-4-carbon, by Google) stopped twice without a report. Finally
a fresh run of gpt-6.3-astra got these texts, the Lean file and the survey, compared the Lean statements
with the questions and the Lean definitions with the written proof; it found no error in the theorems, and
its corrections to the wording are worked in. A helper (model claude-sonnet-5.6, by Anthropic) searched
for earlier answers on 30 December 2026 and found none. Helpers of the model claude-fable-5.2 wrote the
Lean file; the first agent wrote these texts. No human mathematician has taken part yet. Corrections and
references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
