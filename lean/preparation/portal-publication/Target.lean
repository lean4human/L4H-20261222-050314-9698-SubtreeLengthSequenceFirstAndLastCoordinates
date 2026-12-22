import Mathlib

open Classical

/-- The leaves of a graph on `Fin m`: the vertices with exactly one neighbour. -/
noncomputable def leafSet {m : ℕ} (G : SimpleGraph (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun v => (G.neighborSet v).ncard = 1

/-- The span length of a vertex set `A`: the total length of the edges `e` of `G` such that
`A` meets both components of `G` with `e` deleted, that is, the length of the smallest
subtree containing `A`. It is zero when `A` has at most one vertex. -/
noncomputable def spanLength {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin m) =>
      e ∈ G.edgeSet ∧ ∃ a ∈ A, ∃ b ∈ A, ¬ (G.deleteEdges {e}).Reachable a b), len e

/-- `W k` for a listing `f` of the leaves: the span length of the first `k` listed leaves. -/
noncomputable def spanAfter {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) (k : ℕ) : ℝ :=
  spanLength G len ((Finset.univ.filter fun i : Fin n => i.val < k).image f)

/-- The record `(W 2, ..., W n)` of a listing `f` of the `n` leaves, as a list of length `n - 1`. -/
noncomputable def lengthRecord {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) : List ℝ :=
  List.ofFn fun j : Fin (n - 1) => spanAfter G len f (j.val + 2)

/-- The listings of the leaves in some order: the injective maps from `Fin n` to the leaves,
where `n` is the number of leaves. -/
noncomputable def leafListings {m : ℕ} (G : SimpleGraph (Fin m)) :
    Finset (Fin (leafSet G).card → Fin m) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, f i ∈ leafSet G

/-- The length law: the probability that a uniformly random listing of the leaves produces
the record `x`. This is the joint distribution of `(W 2, ..., W n)`. -/
noncomputable def lengthLaw {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (x : List ℝ) : ℝ :=
  (((leafListings G).filter fun f => lengthRecord G len f = x).card : ℝ) /
    ((leafListings G).card : ℝ)

/-- For every listing of the leaves of a tree with at least two leaves, `W 2` is the distance
between the first two listed leaves and `W n` is the total length of the tree. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ),
    G.IsTree → (∀ e ∈ G.edgeSet, 0 < len e) → 2 ≤ (leafSet G).card →
      ∀ f ∈ leafListings G,
        (∀ i j : Fin (leafSet G).card, i.val = 0 → j.val = 1 →
          ∀ p : G.Walk (f i) (f j), p.IsPath → spanAfter G len f 2 = (p.edges.map len).sum) ∧
        spanAfter G len f (leafSet G).card =
          ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin m) => e ∈ G.edgeSet), len e
