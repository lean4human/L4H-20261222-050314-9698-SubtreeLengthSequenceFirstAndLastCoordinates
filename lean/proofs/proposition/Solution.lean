import Target

open SimpleGraph Classical

theorem TreeSpan.edge_in_path_iff {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (acyclic : G.IsAcyclic) {a b : V} (p : G.Walk a b) (path : p.IsPath) (e : Sym2 V) :
    e ∈ p.edges ↔ ¬ (G.deleteEdges {e}).Reachable a b := by
  refine ⟨?_, p.mem_edges_of_not_reachable_deleteEdges⟩
  intro mem reachable
  obtain ⟨u, v⟩ := e
  obtain ⟨q, avoids⟩ := (reachable_deleteEdges_iff_exists_walk).mp reachable
  have same := (acyclic.subsingleton_path a b).elim ⟨p, path⟩ q.toPath
  have sameWalk : p = (q.toPath : G.Walk a b) := congrArg Subtype.val same
  exact avoids (q.edges_toPath_subset_edges (sameWalk ▸ mem))

theorem TreeSpan.pair_length {m : ℕ} (G : SimpleGraph (Fin m))
    (acyclic : G.IsAcyclic) (len : Sym2 (Fin m) → ℝ) {a b : Fin m}
    (p : G.Walk a b) (path : p.IsPath) :
    spanLength G len {a, b} = (p.edges.map len).sum := by
  classical
  have whichEdges :
      (Finset.univ.filter fun e : Sym2 (Fin m) =>
        e ∈ G.edgeSet ∧ ∃ x ∈ ({a, b} : Finset (Fin m)), ∃ y ∈ ({a, b} : Finset (Fin m)),
          ¬ (G.deleteEdges {e}).Reachable x y) = p.edges.toFinset := by
    apply Finset.ext
    intro e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨_, x, hx, y, hy, separated⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (separated Reachable.rfl).elim
      · exact (TreeSpan.edge_in_path_iff acyclic p path e).mpr separated
      · exact (TreeSpan.edge_in_path_iff acyclic p path e).mpr (fun h => separated h.symm)
      · exact (separated Reachable.rfl).elim
    · intro mem
      exact ⟨p.edges_subset_edgeSet mem, a, by simp, b, by simp,
        (TreeSpan.edge_in_path_iff acyclic p path e).mp mem⟩
  unfold spanLength
  calc
    _ = ∑ e ∈ p.edges.toFinset, len e := congrArg (fun s => ∑ e ∈ s, len e) whichEdges
    _ = _ := List.sum_toFinset len path.isTrail.edges_nodup

theorem TreeSpan.leaf_in_side {m : ℕ} (G : SimpleGraph (Fin m))
    (tree : G.IsTree) {u v : Fin m} (adjacent : G.Adj u v) :
    ∃ a ∈ leafSet G, (G.deleteEdges {s(u, v)}).Reachable u a := by
  classical
  let D := G.deleteEdges {s(u, v)}
  let C := D.connectedComponentMk u
  have uMem : u ∈ C := ConnectedComponent.connectedComponentMk_mem
  have disconnected : ¬ D.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adjacent)
  have vOut : v ∉ C := fun mem => disconnected (C.reachable_of_mem_supp uMem mem)
  have leafCriterion (a : Fin m) :
      a ∈ leafSet G ↔ ∃! b, G.Adj a b := by
    simp only [leafSet, Finset.mem_filter, Finset.mem_univ, true_and, ← Set.fintypeCard_eq_ncard,
      card_neighborSet_eq_degree, degree_eq_one_iff_existsUnique_adj]
  have intoD {a b : Fin m} (aNotU : a ≠ u) (aNotV : a ≠ v) (ab : G.Adj a b) :
      D.Adj a b := by
    apply deleteEdges_adj.mpr
    exact ⟨ab, by simp [aNotU, aNotV]⟩
  by_cases trivial : Subsingleton C
  · refine ⟨u, (leafCriterion u).mpr ⟨v, adjacent, ?_⟩, Reachable.rfl⟩
    intro w uw
    by_contra! notV
    have uwD : D.Adj u w := deleteEdges_adj.mpr
      ⟨uw, by simp [notV, adjacent.ne]⟩
    have wMem := C.mem_supp_of_adj_mem_supp uMem uwD
    have same := trivial.elim (⟨u, uMem⟩ : C) ⟨w, wMem⟩
    exact uw.ne (congrArg Subtype.val same)
  · have hD : D.IsAcyclic := tree.isAcyclic.anti (deleteEdges_le _)
    let _ : Nontrivial C := not_subsingleton_iff_nontrivial.mp trivial
    have cTree := hD.isTree_connectedComponent C
    obtain ⟨a, b, ab, da, db⟩ := cTree.exists_ne_and_degree_eq_one
    have liftLeaf (x : C) (deg : C.toSimpleGraph.degree x = 1)
        (notU : x.val ≠ u) : x.val ∈ leafSet G := by
      have notV : x.val ≠ v := fun equal => vOut (equal ▸ x.property)
      obtain ⟨y, xAdjY, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp deg
      apply (leafCriterion x.val).mpr
      refine ⟨y.val, deleteEdges_le _ xAdjY, ?_⟩
      intro z edge
      have dz := intoD notU notV edge
      have inside := C.mem_supp_of_adj_mem_supp x.property dz
      exact congrArg Subtype.val (unique (⟨z, inside⟩ : C) dz)
    by_cases au : a.val = u
    · have bu : b.val ≠ u := fun bu => ab (Subtype.ext (au.trans bu.symm))
      exact ⟨b.val, liftLeaf b db bu, C.reachable_of_mem_supp uMem b.property⟩
    · exact ⟨a.val, liftLeaf a da au, C.reachable_of_mem_supp uMem a.property⟩

theorem TreeSpan.all_leaves_length {m : ℕ} (G : SimpleGraph (Fin m))
    (tree : G.IsTree) (len : Sym2 (Fin m) → ℝ) :
    spanLength G len (leafSet G) =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin m) => e ∈ G.edgeSet), len e := by
  classical
  unfold spanLength
  apply congrArg (fun s => ∑ e ∈ s, len e)
  apply Finset.ext
  intro e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact And.left
  · intro edge
    obtain ⟨u, v⟩ := e
    have uv : G.Adj u v := edge
    obtain ⟨a, leafA, reachA⟩ := TreeSpan.leaf_in_side G tree uv
    obtain ⟨b, leafB, reachB⟩ := TreeSpan.leaf_in_side G tree uv.symm
    rw [Sym2.eq_swap] at reachB
    have distinct : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
      isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic uv)
    exact ⟨edge, a, leafA, b, leafB, fun h => distinct (reachA.trans (h.trans reachB.symm))⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m G len tree _ _ f mem
  obtain ⟨injective, hitsLeaves⟩ := (Finset.mem_filter.mp mem).2
  constructor
  · intro i j hi hj p path
    unfold spanAfter
    have positions : (Finset.univ.filter fun k : Fin (leafSet G).card => k.val < 2) =
        {i, j} := by
      apply Finset.ext
      intro k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro small
        have either : k.val = 0 ∨ k.val = 1 := by omega
        exact either.elim (fun v => Or.inl (Fin.ext (v.trans hi.symm)))
          (fun v => Or.inr (Fin.ext (v.trans hj.symm)))
      · rintro (rfl | rfl) <;> omega
    rw [positions, Finset.image_insert, Finset.image_singleton]
    exact TreeSpan.pair_length G tree.isAcyclic len p path
  · have covers : Finset.univ.image f = leafSet G := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact hitsLeaves i
      · rw [Finset.card_image_of_injective _ injective]
        simp
    unfold spanAfter
    have full : (Finset.univ.filter fun i : Fin (leafSet G).card =>
        i.val < (leafSet G).card) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => i.isLt
    rw [full, covers]
    exact TreeSpan.all_leaves_length G tree len
