# Extension of weak selections does not give collectionwise normality: a space in ZFC

**Questions** (V. Gutev [Gu]). Question 2: "Let X be a space such that for every discrete Z ∈ F(X), each
weak selection for Z can be extended to a continuous weak selection for X. Then, is it true that for every
discrete Z ∈ F(X) there exists a pairwise-disjoint collection {U_z : z ∈ Z} of clopen sets such that z ∈
U_z for each z ∈ Z? In particular, is it true that X is (strongly) cwH?" Question 11: "Let X be a space
such that for every Z ∈ F(X), each continuous weak selection for Z can be extended to a continuous weak
selection for X. Then, is it true that X is collectionwise normal?"

Here F(X) is the set of the nonempty closed subsets of X, with the Vietoris topology; a *weak selection*
for Z is a map f on the subsets of Z with one or two points such that f(S) ∈ S; it is continuous if it is
continuous on this subspace of F(Z). A space is *collectionwise Hausdorff* (cwH) if the points of every
closed discrete set have pairwise disjoint open neighbourhoods, and *collectionwise normal* if for every
discrete family of closed sets there is a discrete family of open sets around its members (we show that
there is not even a pairwise disjoint one); a collectionwise normal space in which points are closed is
cwH. A space is *ultranormal* if any two disjoint closed sets are separated by a clopen set. All spaces in
[Gu] are infinite Hausdorff spaces. The sign ⊂ allows equality.

**Theorem.** There is an ultranormal Hausdorff space X with a closed discrete subset D such that (i) for
every nonempty closed set Z ⊂ X, every continuous weak selection for Z can be extended to a continuous
weak selection for X; (ii) there are no pairwise disjoint open sets U_d ∋ d, d ∈ D. So X is not cwH and
not collectionwise normal, and the answer to both parts of Question 2 and to Question 11 is no.

No axiom beyond ZFC is used. The space is built from a graph on ω₂ that comes from a theorem of S. Shelah
on colourings of the pairs of ω₂ [Sh]. In [C] a first countable space with the property of Question 2 that
is not cwH was given under Martin's axiom and the negation of the continuum hypothesis; the space here
needs no such axiom, but it is much larger (see section 7).

**What is in the Lean file.** Theorem A below (sections 3 to 6), for every graph with the property (G) of
section 2. That there is such a graph (section 2: Shelah's theorem and one paragraph) is not in the Lean
file.

## 1. Tournaments

A *tournament* on a set M is a function T that gives every ordered pair (x,y) of two different points of M
a bit T(x,y) ∈ {0,1} with T(y,x) = 1 − T(x,y). We say that x *beats* y if T(x,y) = 1. A weak selection f
for Z is the same as a tournament on Z: x beats y if f({x,y}) = x.

(1.1) *Let Z be a Hausdorff space. A weak selection for Z is continuous if and only if its tournament T is
locally constant: for any two different points x, y of Z there are neighbourhoods U of x and V of y in Z
with T(u,v) = T(x,y) for all u ∈ U, v ∈ V, u ≠ v.* This is well known, see [Gu, section 2]; in the Lean
file the two directions that we use are `exists_selection_two` and `eta_const`.

So (i) says: every locally constant tournament on a nonempty closed set Z ⊂ X is the restriction of a
locally constant tournament on X.

## 2. The graph

**Property (G).** D is a set with a linear order, κ = |D| is a regular uncountable cardinal, every set {y
∈ D : y ≤ x} has fewer than κ elements, and E is a graph on D (a symmetric irreflexive relation) such
that:

*for every set S ⊂ D with κ elements and all finite sets P_a ⊂ D, a ∈ S, that are pairwise disjoint with a
∈ P_a, there are two different a, a′ ∈ S such that {a,a′} is an edge of E and no other pair {x,y} with x ∈
P_a, y ∈ P_{a′} is an edge.*

In the Lean file this is the structure `MarkedGraph D E`.

**Graph lemma.** There is a graph E on D = ω₂, with the order of the ordinals, with the property (G).

Proof (not in the Lean file). ω₂ is regular, and every ordinal below ω₂ has at most ℵ₁ elements. We use
the theorem Pr₁(ℵ₂, ℵ₂, ℵ₂, ℵ₀) of Shelah [Sh, Theorem 1.1; it is also Conclusion 4.2 with λ = ℵ₀]: there
is a function c from the two-element subsets of ω₂ to ω₂ such that for every family of ℵ₂ pairwise
disjoint finite subsets of ω₂ and every γ < ω₂ there are two members u, v of the family with c({x,y}) = γ
for all x ∈ u, y ∈ v. (This is the definition of Pr₁ in [Sh, Remark 1.2 (2)], where the arXiv text has a
misprint: the second "u_α" must be "u_β", as stage D of the proof of Theorem 1.1 shows.) Choose different
functions h_a : ω₁ → {0,1} for a < ω₂ (there are 2^ℵ₁ ≥ ℵ₂ such functions), and list the finite partial
functions from ω₁ to {0,1}, of which there are ℵ₁, as p_γ, γ < ω₂, with repetitions. Let {a,b} be an edge
if h_a and h_b both extend p_{c({a,b})}. Now let S and the sets P_a be as in (G). For every a ∈ S there is
a finite partial function that h_a extends and no h_x with x ∈ P_a, x ≠ a, extends, because h_x ≠ h_a.
There are only ℵ₁ finite partial functions, so there are γ and a set S′ ⊂ S with ℵ₂ elements such that
this function is p_γ for all a ∈ S′. By the theorem there are a ≠ a′ in S′ with c = γ on all pairs {x,y},
x ∈ P_a, y ∈ P_{a′}. Such a pair is an edge if and only if h_x and h_y extend p_γ, that is, if and only if
x = a and y = a′. ∎

**Theorem A** [`exists_space`]. If (D, E) has the property (G), then the space X = X(D,E) of section 3 and
its subset D are as in the Theorem.

The Theorem follows from Theorem A and the graph lemma. From now on D is a set with a linear order and E
is a graph on D; the property (G) is used only in section 4.

## 3. The space

Let 𝒯 be the set of all tournaments on D. (In the Lean file an element of 𝒯 is a function on all ordered
pairs that is a tournament on the pairs of different points; its values on the pairs (a,a) are arbitrary
and are never used, but two such functions with different values there count as different elements of 𝒯.
The proof is the same.) A *record* r consists of

* a set C_r ⊂ D of *centres*, which is a set {a} with one element or an edge {a,a′} of E;
* a *rank* n_r, a natural number;
* a function u_r from a finite set of subsets of D to {0,1};
* a finite set of *claims* (a, T, b) with a ∈ C_r, T ∈ 𝒯 and b ∈ D \ C_r; we call a the source and b the
  target, and T(a,b) the bit of the claim;

such that the following *rule* holds: if (a, T, b) and (a′, T, b′) are claims of r with the same T and
with a ≠ a′, then their bits are equal, T(a,b) = T(a′,b′), in each of the two cases (R1) b = b′; (R2)
{b,b′} is an edge of E and min{a,a′} < min{b,b′}. There is no condition on two claims with the same
source. So for a record with one centre the rule says nothing.

The points of X are the elements of D and all records [`Pt`]. The records are isolated points. A basic
neighbourhood of a ∈ D is given by a finite set F ⊂ D \ {a}, a number N, a finite set ℬ of subsets of D
and a finite set L of pairs (T, b) with T ∈ 𝒯 and b ∈ D \ {a}; it consists of a and of all records r with

a ∈ C_r, C_r ∩ F = ∅, n_r ≥ N, u_r(A) is defined and u_r(A) = 1 exactly if a ∈ A, for all A ∈ ℬ, (a, T, b)
is a claim of r for all (T, b) ∈ L [`Nb`].

The intersection of two basic neighbourhoods of a is a basic neighbourhood of a (take the unions of the
data and the larger N), so this defines a topology. It has the following properties.

(3.1) *Every subset of D is closed in X, and D is a closed discrete subspace.* The records are isolated,
and a basic neighbourhood of a contains no other point of D.

(3.2) *X is a Hausdorff space.* For a ≠ b in D the neighbourhood of a with F = {b} and any basic
neighbourhood of b are disjoint: the records of the first do not have the centre b. A record r and a point
a ∈ D are separated by {r} and the neighbourhood of a with N = n_r + 1.

(3.3) *For every A ⊂ D the set W_A = A ∪ {r : u_r(A) = 1} is clopen.* It contains the neighbourhood with ℬ
= {A} of each of its points a ∈ A, and its complement contains the neighbourhood with ℬ = {A} of each of
its points a ∈ D \ A.

(3.4) *X is ultranormal.* Let H, K be disjoint closed sets and W = W_A for A = H ∩ D. The set (W \ K) ∪ H
is open, because its points in D are in the open set W \ K. Its complement is ((X \ W) \ H) ∪ K, and the
points of the complement in D are in the open set (X \ W) \ H. So (W \ K) ∪ H is a clopen set that
contains H and does not meet K.

(3.5) *For every a ∈ D and all data F, N, ℬ, L as above there is a record with the only centre a in this
neighbourhood.* Take the rank N, u_r(A) = 1 exactly if a ∈ A for A ∈ ℬ, and the claims (a, T, b) for (T,
b) ∈ L. (So no point of D is isolated; this is not used.)

## 4. The points of D have no pairwise disjoint neighbourhoods

[`not_expansion`] Let (D, E) have the property (G), κ = |D|, and let U_a be an open set that contains a,
for every a ∈ D. Choose a basic neighbourhood of a in U_a, with the data F_a, N_a, ℬ_a, L_a. Let 𝒯_a be
the finite set of the tournaments T that occur in L_a, and

S_a = {a} ∪ F_a ∪ {b : (T, b) ∈ L_a for some T} (a finite subset of D).

We use the Δ-system lemma: if κ is a regular uncountable cardinal and finite sets G_i are given for the
elements i of a set of size κ, then there are a subset I of size κ of this set and a finite set R (the
*root*) such that G_i ∩ G_j = R for all i ≠ j in I [`delta_regular`; the Lean file proves and uses only
G_i ∩ G_j ⊂ R, which is enough below]. We also use that a set of size κ that is the union of fewer than κ
sets has a part of size κ. We pass to smaller sets of indices a, each of size κ, in the following steps.

1. The sets S_a form a Δ-system with a root R. Let P_a = S_a \ R; these sets are pairwise disjoint. 2. a ∉
R (this excludes finitely many a). So a ∈ P_a. 3. If R is not empty: every element of P_a is greater than
max R. Indeed the set of all y ≤ max R has fewer than κ elements, and each of them is in at most one P_a.
4. The sets ℬ_a form a Δ-system with a root ℬ*, and the sets 𝒯_a form a Δ-system with a root 𝒯*. 5. For
every A ∈ ℬ*, either all a are in A or none; and for every T ∈ 𝒯* and b ∈ R the bit T(a,b) is the same for
all a. (Finitely many bits.)

By (G) there are two different indices a, a′ that remain such that {a,a′} is an edge and no other pair
{x,y} with x ∈ P_a, y ∈ P_{a′} is an edge. We define a record r: C_r = {a,a′}; n_r = max(N_a, N_{a′}); u_r
is defined on ℬ_a ∪ ℬ_{a′}, with u_r(A) = 1 exactly if a ∈ A for A ∈ ℬ_a, and exactly if a′ ∈ A for A ∈
ℬ_{a′}; the claims are (a, T, b) for (T, b) ∈ L_a and (a′, T, b) for (T, b) ∈ L_{a′}.

*This is a record.* u_r is well defined: a set A in ℬ_a and in ℬ_{a′} is in ℬ*, and then a ∈ A if and only
if a′ ∈ A by step 5. The targets are not centres: a target b of a claim with the source a is in S_a \ {a},
and a′ ∉ S_a, because a′ ∉ R and a′ ∈ P_{a′}, which is disjoint from P_a. The rule: let (a, T, b) and (a′,
T, b′) be claims with the same T. Then T ∈ 𝒯_a ∩ 𝒯_{a′} = 𝒯*, b ∈ S_a and b′ ∈ S_{a′}. In the case (R1), b
= b′ ∈ S_a ∩ S_{a′} = R, and T(a,b) = T(a′,b) by step 5. In the case (R2), if b or b′ is in R, then
min{b,b′} ≤ max R < min{a,a′} by step 3, so this is not the case (R2). Otherwise b ∈ P_a and b′ ∈ P_{a′},
with b ≠ a and b′ ≠ a′, so {b,b′} is not an edge, and this is not the case (R2) either.

*The record r is in both neighbourhoods*, so U_a and U_{a′} meet: a is a centre, C_r does not meet F_a (a′
∉ S_a as above), and the other conditions hold by the definition of r; the same for a′. ∎

## 5. Extension of tournaments

[`extend`] Let Z ⊂ X be a nonempty closed set and η a locally constant tournament on Z. Let J be the set
of the records in Z, and Y = D ∪ J.

*The tournament H on Y.* The set D \ Z is closed in X by (3.1), and Z is closed, so Y is the union of the
two disjoint sets Z and D \ Z, both closed in Y, and D \ Z is discrete. Let H be η on Z, any fixed
tournament on D \ Z, and let every point of D \ Z beat every point of Z. Then H is a locally constant
tournament on Y. Let T ∈ 𝒯 be the restriction of H to D. It is important that all tournaments on D, and so
T, were used in the definition of X.

*Points of D against records.* For a record r and x ∈ D we define a bit g_r(x), which says if x beats r:
for r ∈ J: g_r(x) = H(x, r); for r ∉ J: g_r(x) = T(x, b) if r has a claim (b, T, x) with this tournament T
and the target x, and g_r(x) = 0 if there is no such claim. This does not depend on the claim: for two
claims (b, T, x) and (b′, T, x) with b ≠ b′ the rule (R1) gives T(b,x) = T(b′,x). Let A_r = {x ∈ D :
g_r(x) = 1}.

*Records against records.* Let r ≠ s be records that are not both in J. A *witness* for the ordered pair
(r, s) is a pair (a, b) of points of D such that

(a, T, b) is a claim of r, (b, T, a) is a claim of s, g_s(a) = T(a,b) and g_r(b) = T(b,a).

(5.1) *All witnesses (a, b) for (r, s) have the same bit T(a,b).* Let (a, b) and (a′, b′) be witnesses. If
a = a′ and b ≠ b′, then (b, T, a) and (b′, T, a) are claims of s, and T(b,a) = T(b′,a) by (R1). If a ≠ a′
and b = b′, use (R1) in r. If a ≠ a′ and b ≠ b′, then {a,a′} = C_r and {b,b′} = C_s are edges, and they
are disjoint, because b and b′ are targets of claims of r. So min{a,a′} ≠ min{b,b′}. If min{a,a′} <
min{b,b′}, then (R2) for the claims (a, T, b), (a′, T, b′) of r gives T(a,b) = T(a′,b′). If min{b,b′} <
min{a,a′}, then (R2) for the claims (b, T, a), (b′, T, a′) of s gives T(b,a) = T(b′,a′), which is the
same.

(a, b) is a witness for (r, s) if and only if (b, a) is a witness for (s, r). (For a record that is not in
J the condition on g in the definition of a witness follows from its claim; the condition matters for the
records in J, whose bits against the points of D are given by H.)

*The tournament Φ on X.* Φ = H on Y. For x ∈ D and a record r: Φ(x, r) = g_r(x) (for r ∈ J this is H). For
two records r ≠ s that are not both in J: if there is a witness (a, b) for (r, s), then Φ(r, s) = T(a,b);
this is a tournament on these pairs by (5.1). If there is no witness for (r, s), and so none for (s, r),
let r be the record with the greater rank (if the ranks are equal: the greater one in a fixed linear order
of the records), and Φ(r, s) = 1 if u_r(A_s) is defined and equal to 1, and Φ(r, s) = 0 otherwise; Φ(s, r)
= 1 − Φ(r, s).

Φ is a tournament on X, and it is η on Z. We show that it is locally constant. A pair of two records needs
no proof.

*Near (x, s), x ∈ D, s a record.* Let U be the basic neighbourhood of x with N = n_s + 1, ℬ = {A_s}, and F
the set of the targets of the claims of s other than x; if s ∈ J, make U smaller such that H(y, s) = H(x,
s) for all y ∈ U ∩ Y (H is locally constant on Y, and s is isolated). Let r ≠ s be a record in U; we show
Φ(r, s) = g_s(x) = Φ(x, s). If r and s are in J: Φ(r, s) = H(r, s) = H(x, s). Otherwise, if there is a
witness (a, b) for (r, s): a is a centre of r and the target of a claim of s; as C_r ∩ F = ∅, we get a =
x, and Φ(r, s) = T(x,b) = g_s(x) by the definition of a witness. If there is no witness: r has the greater
rank, and Φ(r, s) = u_r(A_s), which is 1 exactly if x ∈ A_s, that is, if g_s(x) = 1.

*Near (x, y), x ≠ y in D.* Let e = T(x,y) = H(x,y). As H is locally constant on Y, there are disjoint open
sets U ∋ x and V ∋ y of X with H(p, q) = e for all p ∈ U ∩ Y, q ∈ V ∩ Y. Make them smaller: U is a basic
neighbourhood of x with (T, y) ∈ L, and V is a basic neighbourhood of y with (T, x) ∈ L. So every record
in U has the claim (x, T, y), and every record in V has the claim (y, T, x). For a record r ∈ U we have
g_r(y) = 1 − e: if r ∈ J, then g_r(y) = H(y, r) = 1 − H(r, y) = 1 − e; if r ∉ J, then g_r(y) = T(y,x) = 1
− e by the claim. So Φ(r, y) = e. In the same way g_s(x) = e for a record s ∈ V, so Φ(x, s) = e. For
records r ∈ U and s ∈ V: if both are in J, then Φ(r, s) = H(r, s) = e. Otherwise (x, y) is a witness for
(r, s): the two claims are there, g_s(x) = e = T(x,y) and g_r(y) = 1 − e = T(y,x). So Φ(r, s) = T(x,y) =
e. So Φ = e on all pairs (p, q) with p ∈ U, q ∈ V. ∎

## 6. Proof of Theorem A

X is Hausdorff by (3.2) and ultranormal by (3.4); D is closed and discrete by (3.1), and infinite. (i) is
section 5 with (1.1), and (ii) is section 4. The family of the sets {d}, d ∈ D, is a discrete family of
closed sets, so by (ii) X is not collectionwise normal [`question_11_of_graph`]; and D is a closed
discrete set whose points have no pairwise disjoint open neighbourhoods, so they have no pairwise disjoint
clopen neighbourhoods, and X is not cwH and not strongly cwH [`question_2_of_graph`]. ∎

## 7. Remarks (not in the Lean file)

* *The size of the space.* In the space of the Theorem, D has ℵ₂ points, and no point of D has a countable
  base of neighbourhoods. The space of [C] is first countable, but needs an axiom. We do not know how
  small, in ZFC, a space as in the Theorem can be.
* *Why the graph.* If all sets of two points of D were allowed as sets of centres, with the rule (R1)
  only, the bit in (5.1) would not be well defined; if the rule asked for equal bits for all pairs of
  claims with different sources, the record of section 4 need not exist. The property (G) gives two
  neighbourhoods a record in common "at one pair of points only".
* *ℵ₁.* We do not know if there is such a space with |D| = ℵ₁ in ZFC. Under Martin's axiom and the
  negation of the continuum hypothesis there is a first countable space with the property of Question 2
  and a closed discrete set of size ℵ₁ without pairwise disjoint open neighbourhoods [C].

## 8. The Lean file

`TournamentSpace.lean` contains a complete proof of Theorem A: `exists_space`, and in the form of the
questions `question_2_of_graph` and `question_11_of_graph`, both with the hypothesis that some (D, E) has
the property (G) (`TournamentSpace.MarkedGraph D E`); that such a graph exists is not formalised.
`CollectionwiseNormal` asks only for pairwise disjoint open sets around the members of a discrete family
of closed sets, so its negation is the stronger statement. The definitions of a continuous weak selection
(`IsSelection`, `finiteFamily`) are copied from the formal-conjectures project; `WeakSelectionsExtend Z`
says that every continuous weak selection for Z extends to a continuous weak selection for X.

## References

* [C] *Weak selections on the Cantor tree over a Q-set: a positive answer to Question 2 of Gutev's survey
  is not provable in ZFC*, https://github.com/m5991/weak-selections-cantor-tree, 30 December 2026.
* [Gu] V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2.
* [Sh] S. Shelah, *Colouring and non-productivity of ℵ₂-c.c.*, Ann. Pure Appl. Logic 84 (1997), 153–174,
  arXiv:math/9609218.
