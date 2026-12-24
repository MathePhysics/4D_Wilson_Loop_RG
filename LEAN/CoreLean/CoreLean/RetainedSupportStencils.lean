module

public import CoreLean.RetainedSupportGeometry

@[expose] public section

/-! The exact link stencils of the physical plaquettes and currents. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths SupportCont PairConcrete
open scoped Classical

noncomputable section

variable (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Link" => Fin 4 × Fine

/-- The positively oriented links read by one plaquette. -/
def supportPlaquetteLinks (κ i : Fin 4) (x : Fine) : Finset Link :=
  {(κ, x), (i, x + unit _ κ), (κ, x + unit _ i), (i, x)}

/-- The positively oriented links of the six plaquettes read by the current. -/
def supportCurrentLinks (i : Fin 4) (x : Fine) : Finset Link :=
  Finset.univ.biUnion fun κ : Fin 4 => if κ ≠ i then
    supportPlaquetteLinks S κ i x ∪ supportPlaquetteLinks S κ i (x - unit _ κ) else ∅

theorem supportPlaquetteLinks_inside (W : Set Fine) (κ i : Fin 4) (x : Fine) :
    (supportPlaquetteLinks S κ i x : Set Link) ⊆ supportBondSet S W ↔ PlaqIn W κ i x := by
  unfold supportPlaquetteLinks
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
  change
    ((x ∈ W ∧ x + unit _ κ ∈ W) ∧
      (x + unit _ κ ∈ W ∧ x + unit _ κ + unit _ i ∈ W) ∧
      (x + unit _ i ∈ W ∧ x + unit _ i + unit _ κ ∈ W) ∧
      (x ∈ W ∧ x + unit _ i ∈ W)) ↔ _
  rw [add_right_comm x (unit _ i) (unit _ κ)]
  unfold PlaqIn
  tauto

theorem supportCurrentLinks_inside (W : Set Fine) (i : Fin 4) (x : Fine) :
    (supportCurrentLinks S i x : Set Link) ⊆ supportBondSet S W ↔ Six (PlaqIn W) i x := by
  constructor
  · intro h κ hκ
    have hK : (supportPlaquetteLinks S κ i x ∪ supportPlaquetteLinks S κ i (x - unit _ κ) : Finset Link) ⊆
        supportCurrentLinks S i x := by
      intro b hb
      exact Finset.mem_biUnion.mpr ⟨κ, Finset.mem_univ _, by simpa only [if_pos hκ] using hb⟩
    exact ⟨(supportPlaquetteLinks_inside S W κ i x).mp (fun b hb => h (hK (Finset.mem_union.mpr (Or.inl hb)))),
      (supportPlaquetteLinks_inside S W κ i (x - unit _ κ)).mp
        (fun b hb => h (hK (Finset.mem_union.mpr (Or.inr hb))))⟩
  · intro h b hb
    obtain ⟨κ, _, hK⟩ := Finset.mem_biUnion.mp hb
    by_cases hκ : κ = i
    · simp [hκ] at hK
    rw [if_pos hκ] at hK
    rcases Finset.mem_union.mp hK with h₀ | h₁
    · exact (supportPlaquetteLinks_inside S W κ i x).mpr (h κ hκ).1 h₀
    · exact (supportPlaquetteLinks_inside S W κ i (x - unit _ κ)).mpr (h κ hκ).2 h₁

private theorem supportPlaquetteLinks_dist (κ i : Fin 4) (x : Fine) {b : Link}
    (hb : b ∈ supportPlaquetteLinks S κ i x) :
    dist (S.ef b.2) (S.ef x) ≤ 2 * a0 S ∧
      dist (S.ef (b.2 + unit _ b.1)) (S.ef x) ≤ 2 * a0 S := by
  have ha := (a0_pos S).le
  have hκ := support_neighbor_dist S x κ
  have hi := support_neighbor_dist S x i
  have hBoth : dist (S.ef (x + unit _ κ + unit _ i)) (S.ef x) ≤ 2 * a0 S :=
    (dist_triangle _ (S.ef (x + unit _ κ)) _).trans
      ((add_le_add (support_neighbor_dist S (x + unit _ κ) i) hκ).trans_eq (by ring))
  simp only [supportPlaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨by rw [dist_self]; positivity, hκ.trans (by linarith)⟩
  · exact ⟨hκ.trans (by linarith), hBoth⟩
  · exact ⟨hi.trans (by linarith), by rwa [add_right_comm]⟩
  · exact ⟨by rw [dist_self]; positivity, hi.trans (by linarith)⟩

private theorem support_neighbor_sub_dist (κ : Fin 4) (x : Fine) :
    dist (S.ef (x - unit _ κ)) (S.ef x) ≤ a0 S := by
  have h := support_neighbor_dist S (x - unit _ κ) κ
  rw [sub_add_cancel] at h
  rw [dist_comm]
  exact h

theorem supportCurrentLinks_dist (i : Fin 4) (x : Fine) {b : Link}
    (hb : b ∈ supportCurrentLinks S i x) :
    dist (S.ef b.2) (S.ef x) ≤ 3 * a0 S ∧
      dist (S.ef (b.2 + unit _ b.1)) (S.ef x) ≤ 3 * a0 S := by
  obtain ⟨κ, _, hκ⟩ := Finset.mem_biUnion.mp hb
  by_cases hki : κ = i
  · simp [hki] at hκ
  have ha := (a0_pos S).le
  rw [if_pos hki] at hκ
  rcases Finset.mem_union.mp hκ with h | h
  · have hd := supportPlaquetteLinks_dist S κ i x h
    exact ⟨hd.1.trans (by linarith), hd.2.trans (by linarith)⟩
  · have hd := supportPlaquetteLinks_dist S κ i (x - unit _ κ) h
    have hp := support_neighbor_sub_dist S κ x
    have grow (y : Fine) (h : dist (S.ef y) (S.ef (x - unit _ κ)) ≤ 2 * a0 S) :
        dist (S.ef y) (S.ef x) ≤ 3 * a0 S := by
      calc
        _ ≤ dist (S.ef y) (S.ef (x - unit _ κ)) + dist (S.ef (x - unit _ κ)) (S.ef x) :=
          dist_triangle (S.ef y) (S.ef (x - unit _ κ)) (S.ef x)
        _ ≤ 2 * a0 S + a0 S := add_le_add h hp
        _ = _ := by ring
    exact ⟨grow b.2 hd.1, grow (b.2 + unit _ b.1) hd.2⟩

private theorem support_stencil_off_active {W : Set Fine} (hW : SupportCollar S W)
    (x : Fine) (T : Set Link)
    (hNear : ∀ b ∈ T, dist (S.ef b.2) (S.ef x) ≤ 3 * a0 S ∧
      dist (S.ef (b.2 + unit _ b.1)) (S.ef x) ≤ 3 * a0 S)
    (hOut : ¬T ⊆ supportBondSet S W) :
    ∀ b ∈ T, b ∉ supportInteriorBonds S := by
  intro b hb he
  have h₆ : 6 * a0 S ≤ 2 * sp S.L S.k 1 := by
    have h₀ : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hl := mul_le_mul_of_nonneg_right h₀ (a0_pos S).le
    change 6 * a0 S ≤ 2 * ((S.L : ℝ)^1 * a0 S)
    rw [pow_one]
    linarith
  have hLocal (y : Fine) (hy : y ∈ S.toDomSeq.Ω 1) (hy' : dist (S.ef y) (S.ef x) ≤ 3 * a0 S) :
      T ⊆ supportBondSet S W := by
    intro d hd
    have h (z : Fine) (hz : dist (S.ef z) (S.ef x) ≤ 3 * a0 S) : z ∈ W := by
      apply hW z (S.ef y) (S.mem_toDomSeq_Ω.mp hy)
      have hxy' : dist (S.ef x) (S.ef y) ≤ 3 * a0 S := by rwa [dist_comm]
      calc
        _ ≤ dist (S.ef z) (S.ef x) + dist (S.ef x) (S.ef y) := dist_triangle _ _ _
        _ ≤ 3 * a0 S + 3 * a0 S := add_le_add hz hxy'
        _ = 6 * a0 S := by ring
        _ ≤ _ := h₆
    exact ⟨h _ (hNear d hd).1, h _ (hNear d hd).2⟩
  rcases he with he | he
  · exact hOut (hLocal b.2 he (hNear b hb).1)
  · exact hOut (hLocal _ he (hNear b hb).2)

theorem supportPlaquetteLinks_off_active {W : Set Fine} (hW : SupportCollar S W)
    (κ i : Fin 4) (x : Fine) (hx : ¬PlaqIn W κ i x) :
    ∀ b ∈ (supportPlaquetteLinks S κ i x : Set Link), b ∉ supportInteriorBonds S := by
  apply support_stencil_off_active S hW x _
  · intro b hb
    have h := supportPlaquetteLinks_dist S κ i x hb
    have he : 2 * a0 S ≤ 3 * a0 S := by linarith [(a0_pos S).le]
    exact ⟨h.1.trans he, h.2.trans he⟩
  · exact fun h => hx ((supportPlaquetteLinks_inside S W κ i x).mp h)

theorem supportCurrentLinks_off_active {W : Set Fine} (hW : SupportCollar S W)
    (i : Fin 4) (x : Fine) (hx : ¬Six (PlaqIn W) i x) :
    ∀ b ∈ (supportCurrentLinks S i x : Set Link), b ∉ supportInteriorBonds S :=
  support_stencil_off_active S hW x _ (fun _ hb => supportCurrentLinks_dist S i x hb)
    (fun h => hx ((supportCurrentLinks_inside S W i x).mp h))

/-- Any bond touching the active domain has its entire current star in the support. -/
theorem support_active_current_inside {W : Set Fine} (hW : SupportCollar S W)
    (i : Fin 4) (x : Fine) (h : (i, x) ∈ supportInteriorBonds S) :
    Six (PlaqIn W) i x := by
  by_contra h'
  obtain ⟨κ, hκ⟩ := exists_ne i
  have hb : (i, x) ∈ supportCurrentLinks S i x := by
    exact Finset.mem_biUnion.mpr ⟨κ, Finset.mem_univ _, by simp [hκ, supportPlaquetteLinks]⟩
  exact supportCurrentLinks_off_active S hW i x h' (i, x) hb h

variable {N : ℕ} [NeZero N]
local notation "Cfg" => Config N (SequenceAverages.N0 S)

theorem support_plaq_local (U U' : Cfg) (κ i : Fin 4) (x : Fine)
    (h : ∀ b ∈ supportPlaquetteLinks S κ i x, U b.1 b.2 = U' b.1 b.2) :
    plaq U κ i x = plaq U' κ i x := by
  rw [plaq_eq, plaq_eq,
    h (κ, x) (by simp [supportPlaquetteLinks]),
    h (i, x + unit _ κ) (by simp [supportPlaquetteLinks]),
    h (κ, x + unit _ i) (by simp [supportPlaquetteLinks]),
    h (i, x) (by simp [supportPlaquetteLinks])]

private theorem support_plaq_bondsAgree (U U' : Cfg) (κ i : Fin 4) (x : Fine)
    (h : ∀ b ∈ supportPlaquetteLinks S κ i x, U b.1 b.2 = U' b.1 b.2) :
    BondsAgree U U' κ i x :=
  ⟨h (κ, x) (by simp [supportPlaquetteLinks]),
    h (i, x + unit _ κ) (by simp [supportPlaquetteLinks]),
    h (κ, x + unit _ i) (by simp [supportPlaquetteLinks]),
    h (i, x) (by simp [supportPlaquetteLinks])⟩

theorem support_current_local {G : GaugeGroup N} (hG : G.LieInput)
    (U U' : Cfg) (i : Fin 4) (x : Fine)
    (h : ∀ b ∈ supportCurrentLinks S i x, U b.1 b.2 = U' b.1 b.2) :
    current (aC S) hG U i x = current (aC S) hG U' i x := by
  apply SupportCont.current_local
  intro κ hκ
  have hK (b : Link)
      (hb : b ∈ supportPlaquetteLinks S κ i x ∪ supportPlaquetteLinks S κ i (x - unit _ κ)) :
      U b.1 b.2 = U' b.1 b.2 :=
    h b (Finset.mem_biUnion.mpr ⟨κ, Finset.mem_univ _, by simpa only [if_pos hκ] using hb⟩)
  exact ⟨support_plaq_bondsAgree S U U' κ i x
      (fun b hb => hK b (Finset.mem_union.mpr (Or.inl hb))),
    support_plaq_bondsAgree S U U' κ i (x - unit _ κ)
      (fun b hb => hK b (Finset.mem_union.mpr (Or.inr hb)))⟩

end

end CoreLean.RetainedVariational
