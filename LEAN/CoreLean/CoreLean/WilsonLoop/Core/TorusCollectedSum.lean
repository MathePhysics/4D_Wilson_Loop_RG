module

public import CoreLean.WilsonLoop.Core.TorusStepTerms

@[expose] public section

/-!
# The Collected Terms on Two Tori

The contraction `X ↦ X^{(D)}` commutes with a small shift into a second torus. Hence the domains which are collected into `X̂` correspond to those which are collected into the image of `X̂`,
and the sums `𝐄'(X̂, q, z)` of the collected `𝐑`-terms agree on the two tori, if the families of the `𝐑`-terms agree on the small domains (`thm:collected-step`(ii)).

## Main Statements

* `LocalShift.injOn`, `LocalShift.symm`: a shift is injective on its set, and its inverse is a shift.
* `LocalShift.contractIter_image`: **the contraction commutes with a shift**.
* `RTermFamily.collectedInto_shift`: **the collected sums agree on two tori**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps CubeGrid

variable {N : ℕ}

/-! ### The inverse of a shift -/

namespace LocalShift

variable {n n' d : ℕ} {Y : Set (Site n)} (τ : LocalShift n n' d Y)

/-- **A small shift is injective** on its set. -/
theorem injOn : InjOn τ.map Y := by
  intro x hx y hy h
  funext μ
  have h1 : ((τ.lift x μ + τ.v μ : ℤ) : ZMod n') = ((τ.lift y μ + τ.v μ : ℤ) : ZMod n') := congrFun h μ
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h3 := τ.lift_box x hx μ
  have h4 := τ.lift_box y hy μ
  have h5 := τ.side_lt.2
  have h6 : τ.lift y μ + τ.v μ - (τ.lift x μ + τ.v μ) = 0 := Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
  rw [← τ.lift_spec x hx μ, ← τ.lift_spec y hy μ, show τ.lift x μ = τ.lift y μ by omega]

/-- **The inverse of a shift**, on the image of its set. -/
def symm : LocalShift n' n d (τ.map '' Y) where
  lift x' μ := τ.lift (Function.invFunOn τ.map Y x') μ + τ.v μ
  v μ := -τ.v μ
  corner μ := τ.corner μ + τ.v μ
  side := τ.side
  lift_spec x' hx' μ := congrFun (Function.invFunOn_eq hx') μ
  lift_box x' hx' μ := by
    have h := τ.lift_box _ (Function.invFunOn_mem hx') μ
    omega
  side_lt := ⟨τ.side_lt.2, τ.side_lt.1⟩
  dvd μ := (τ.dvd μ).neg_right

/-- The inverse of a shift takes the image of a site to the site. -/
theorem symm_map {x : Site n} (hx : x ∈ Y) : τ.symm.map (τ.map x) = x := by
  have h1 : Function.invFunOn τ.map Y (τ.map x) = x := τ.injOn (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  funext μ
  show ((τ.lift (Function.invFunOn τ.map Y (τ.map x)) μ + τ.v μ + -τ.v μ : ℤ) : ZMod n) = x μ
  rw [h1, add_neg_cancel_right]
  exact τ.lift_spec x hx μ

/-- The image under the inverse. -/
theorem symm_image {A : Finset (Site n)} (hA : (A : Set (Site n)) ⊆ Y) {A' : Finset (Site n')} (h : A.image τ.map = A') : A'.image τ.symm.map = A := by
  rw [← h, Finset.image_image]
  exact (Finset.image_congr fun x hx => τ.symm_map (hA hx)).trans Finset.image_id

/-- A set whose image under the inverse is `A` is the image of `A`. -/
theorem image_of_symm_image {A' : Finset (Site n')} (hA : (A' : Set (Site n')) ⊆ τ.map '' Y) {A : Finset (Site n)} (h : A'.image τ.symm.map = A) : A.image τ.map = A' := by
  rw [← h, Finset.image_image]
  refine (Finset.image_congr fun x' hx' => ?_).trans Finset.image_id
  obtain ⟨x, hx, rfl⟩ := hA hx'
  exact congrArg τ.map (τ.symm_map hx)

end LocalShift

/-! ### The contraction along a grid map -/

section Grid

variable {S S' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))}

/-- The inverse comparison of two sequences. -/
theorem SameScales.symm (h : SameScales S S' n) : SameScales S' S n where
  k_eq := h.k_eq.symm
  L_eq := h.L_eq.symm
  mM_eq := h.mM_eq.symm
  lt_k := h.lt_k.trans_eq h.k_eq.symm
  wide := h.wide'
  wide' := h.wide
  large := by rw [h.L_eq]; exact h.large'
  large' := by rw [h.L_eq]; exact h.large

/-- The comparison at a smaller scale. -/
theorem SameScales.of_le (h : SameScales S S' n) {i : ℕ} (hi : i ≤ n) : SameScales S S' i where
  k_eq := h.k_eq
  L_eq := h.L_eq
  mM_eq := h.mM_eq
  lt_k := (Nat.succ_le_succ hi).trans h.lt_k
  wide := h.wide
  wide' := h.wide'
  large := by have h1 := Nat.pow_le_pow_right S.Lpos hi; have h2 := h.large; omega
  large' := by have h1 := Nat.pow_le_pow_right S.Lpos hi; have h2 := h.large'; omega

/-- The cubes of a union of cubes in `X₀` have their centres in `X₀`. -/
theorem subset_cubeS_of_unionSites {i : ℕ} (hiS : i ≤ S.k) {A : Finset (stepGrid S hiS).Idx} (hA : ((stepGrid S hiS).unionSites A : Set (Site (SequenceAverages.N0 S))) ⊆ X₀) :
    A ⊆ cubeS S X₀ i := fun c hc => by
  have h1 : (stepGrid S hiS).cubeOf ((stepGrid S hiS).centre c) = c := CubeGrid.cubeOf_centre (g := stepGrid S hiS) c
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [← centre_eq_refSite S hiS c]
  exact hA (CubeGrid.mem_unionSites.2 (h1.symm ▸ hc))

/-- **The image of a union of cubes** of `π_i` is the union of the images of the cubes. -/
theorem image_unionSites (τ : GridMap S S' n X₀) (hs : SameScales S S' n) {i : ℕ} (hi : i ≤ n + 1) (hiS : i ≤ S.k) (hiS' : i ≤ S'.k) {A : Finset (stepGrid S hiS).Idx}
    (hA : ((stepGrid S hiS).unionSites A : Set (Site (SequenceAverages.N0 S))) ⊆ X₀) :
    τ.map '' ((stepGrid S hiS).unionSites A : Set (Site (SequenceAverages.N0 S))) = ((stepGrid S' hiS').unionSites (A.image (cubeφ τ i)) : Set (Site (SequenceAverages.N0 S'))) := by
  have hAc := subset_cubeS_of_unionSites hiS hA
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : (stepGrid S hiS).cubeOf x ∈ A := CubeGrid.mem_unionSites.1 hx
    refine CubeGrid.mem_unionSites.2 ?_
    rw [(cubeOf_map τ hs.k_eq hs.L_eq hs.mM_eq hs.lt_k hi hiS hiS' (hA hx) (hAc h1)).2 rfl]
    exact Finset.mem_image_of_mem _ h1
  · intro hy
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 (CubeGrid.mem_unionSites.1 hy)
    obtain ⟨x, hx, hxy⟩ := exists_map_eq_of_cubeOf τ hs.k_eq hs.L_eq hs.mM_eq hs.lt_k hs.wide hs.wide' hi hiS hiS' (fun x hx => hA (CubeGrid.mem_unionSites.2 (hx.symm ▸ hc))) e.symm
    exact ⟨x, CubeGrid.mem_unionSites.2 (hx.symm ▸ hc), hxy⟩

/-- The image of a connected union of cubes is connected. -/
theorem isConn_image_cubeφ (τ : GridMap S S' n X₀) (hs : SameScales S S' n) {i : ℕ} (hi : i ≤ n + 1) (hiS : i ≤ S.k) (hiS' : i ≤ S'.k) {A : Finset (stepGrid S hiS).Idx}
    (hA : ((stepGrid S hiS).unionSites A : Set (Site (SequenceAverages.N0 S))) ⊆ X₀) (hc : Cubes.IsConn A) :
    Cubes.IsConn (m := (stepGrid S' hiS').num) (A.image (cubeφ τ i)) :=
  ((cubeIso τ hs.k_eq hs.L_eq hs.mM_eq hs.lt_k hs.wide hs.wide' hi).conn_iff (subset_cubeS_of_unionSites hiS hA)).2 hc

/-- **The contraction of a union of cubes is carried by a grid map.** -/
theorem image_meet (τ : GridMap S S' n X₀) (hs : SameScales S S' n) (hn : n ≤ S.k) (hn' : n ≤ S'.k) (h1 : n + 1 ≤ S.k) (h1' : n + 1 ≤ S'.k) {A : Finset (stepGrid S hn).Idx}
    {A' : Finset (stepGrid S' hn').Idx}
    (hAA : τ.map '' ((stepGrid S hn).unionSites A : Set (Site (SequenceAverages.N0 S))) = ((stepGrid S' hn').unionSites A' : Set (Site (SequenceAverages.N0 S'))))
    (hA : ((stepGrid S h1).unionSites (meet (stepGrid S hn) (stepGrid S h1) A) : Set (Site (SequenceAverages.N0 S))) ⊆ X₀) :
    τ.map '' ((stepGrid S h1).unionSites (meet (stepGrid S hn) (stepGrid S h1) A) : Set (Site (SequenceAverages.N0 S))) =
      ((stepGrid S' h1').unionSites (meet (stepGrid S' hn') (stepGrid S' h1') A') : Set (Site (SequenceAverages.N0 S'))) := by
  have hd : (stepGrid S hn).side ∣ (stepGrid S h1).side := pow_dvd_pow _ (Nat.le_succ _)
  have hd' : (stepGrid S' hn').side ∣ (stepGrid S' h1').side := pow_dvd_pow _ (Nat.le_succ _)
  have h2 : ((stepGrid S hn).unionSites (Cubes.enlarge A) : Set (Site (SequenceAverages.N0 S))) ⊆ X₀ := Subset.trans (Finset.coe_subset.2 (unionSites_enlarge_subset_meet hd A)) hA
  have h3 : ((stepGrid S hn).unionSites A : Set (Site (SequenceAverages.N0 S))) ⊆ X₀ := Subset.trans (Finset.coe_subset.2 (unionSites_mono (Cubes.subset_enlarge A))) h2
  obtain rfl : A.image (cubeφ τ n) = A' := unionSites_injective (Finset.coe_injective ((image_unionSites τ hs (Nat.le_succ n) hn hn' h3).symm.trans hAA))
  have e1 : meet (stepGrid S hn) (stepGrid S h1) A = Contracted.Grid.prime (scaleCells_succ S h1) A := meet_eq_prime hd (scaleCells_succ S h1) A
  have e2 : meet (stepGrid S' hn') (stepGrid S' h1') (A.image (cubeφ τ n)) = Contracted.Grid.prime (scaleCells_succ S' h1') (A.image (cubeφ τ n)) :=
    meet_eq_prime hd' (scaleCells_succ S' h1') _
  have h4 := subset_cubeS_of_unionSites h1 hA
  have h5 : Contracted.Grid.tilde (g := scaleGrid S n) A ⊆ cubeS S X₀ n := (Contracted.Grid.enlarge_eq_tilde (g := scaleGrid S n) A).symm.subset.trans (subset_cubeS_of_unionSites hn h2)
  have e3 := prime_cubeφ τ hs.k_eq hs.L_eq hs.mM_eq h1 hs.wide hs.wide' h5 h1' (e1 ▸ h4)
  exact (image_unionSites τ hs le_rfl h1 h1' hA).trans (congrArg (fun B : Finset (stepGrid S' h1').Idx => ((stepGrid S' h1').unionSites B : Set (Site (SequenceAverages.N0 S'))))
    ((congrArg (Finset.image (cubeφ τ (n + 1))) e1).trans (e3.symm.trans e2.symm)))

end Grid

/-! ### The contraction along a shift -/

/-- The cubes of a union on a lattice of the same size, with their contraction. -/
theorem exists_cast_idx {m n : ℕ} [NeZero m] [NeZero n] (e : m = n) (g G : CubeGrid m) (g₂ G₂ : CubeGrid n) (hg : g₂.side = g.side) (hG : G₂.side = G.side) (A : Finset g.Idx) :
    ∃ A₂ : Finset g₂.Idx, (Cubes.IsConn A₂ ↔ Cubes.IsConn A) ∧ (g₂.unionSites A₂ : Set (Site n)) = Site.cast e '' (g.unionSites A : Set (Site m)) ∧
      (G₂.unionSites (meet g₂ G₂ A₂) : Set (Site n)) = Site.cast e '' (G.unionSites (meet g G A) : Set (Site m)) := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hg
  obtain rfl := CubeGrid.eq_of_side hG
  exact ⟨A, Iff.rfl, (Set.image_id _).symm, (Set.image_id _).symm⟩

section Shift

variable {C₁ C₂ : CubeSystem} {he₁ : C₁.eM ≤ C₁.mT} {he₂ : C₂.eM ≤ C₂.mT} {R₁ R₂ : ℕ} [NeZero R₁] [NeZero R₂] {D₁ : DomainSeq C₁.toScales C₁.eM he₁ R₁}
  {D₂ : DomainSeq C₂.toScales C₂.eM he₂ R₂} {d : ℕ} {Y : Set (Site C₁.size)}

/-- **One step of the contraction is carried by a shift.** -/
theorem LocalShift.meet_image (τ : LocalShift C₁.size C₂.size d Y) {i : ℕ} (hs : SameScales D₁.toSeqDom D₂.toSeqDom i) (hd : C₁.L ^ (C₁.eM + i + 1) ∣ d) (hi₁ : i ≤ C₁.k) (hi₂ : i ≤ C₂.k)
    (h₁ : i + 1 ≤ C₁.k) (h₂ : i + 1 ≤ C₂.k) {A : Finset (C₁.pi i hi₁).Idx} {A' : Finset (C₂.pi i hi₂).Idx} (hAA : ((C₁.pi i hi₁).unionSites A).image τ.map = (C₂.pi i hi₂).unionSites A')
    (hY : ((C₁.pi (i + 1) h₁).unionSites (meet (C₁.pi i hi₁) (C₁.pi (i + 1) h₁) A) : Set (Site C₁.size)) ⊆ Y) :
    ((C₁.pi (i + 1) h₁).unionSites (meet (C₁.pi i hi₁) (C₁.pi (i + 1) h₁) A)).image τ.map = (C₂.pi (i + 1) h₂).unionSites (meet (C₂.pi i hi₂) (C₂.pi (i + 1) h₂) A') := by
  obtain ⟨B, -, hB, hBm⟩ := exists_cast_idx D₁.size_eq_N0 (C₁.pi i hi₁) (C₁.pi (i + 1) h₁) (stepGrid D₁.toSeqDom hi₁) (stepGrid D₁.toSeqDom h₁) rfl rfl A
  obtain ⟨B', -, hB', hBm'⟩ := exists_cast_idx D₂.size_eq_N0 (C₂.pi i hi₂) (C₂.pi (i + 1) h₂) (stepGrid D₂.toSeqDom hi₂) (stepGrid D₂.toSeqDom h₂) rfl rfl A'
  have h3 := (τ.toGridMap_image D₁ D₂ hd (X₀ := Site.cast D₁.size_eq_N0 '' Y) subset_rfl).2 hAA
  rw [← hB, ← hB'] at h3
  have h4 := image_meet _ hs hi₁ hi₂ h₁ h₂ h3 (hBm.subset.trans (image_mono hY))
  rw [hBm, hBm'] at h4
  exact (τ.toGridMap_image D₁ D₂ hd subset_rfl).1 h4

/-- **The contraction `X ↦ X^{(D)}` commutes with a shift** of the set of `X^{(D)}`. -/
theorem LocalShift.contractIter_image (τ : LocalShift C₁.size C₂.size d Y) {j D : ℕ} (hs : ∀ i, i < j + D → SameScales D₁.toSeqDom D₂.toSeqDom i) (hd : C₁.L ^ (C₁.eM + (j + D)) ∣ d)
    (h₁ : j + D ≤ C₁.k) (h₂ : j + D ≤ C₂.k) (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k) {X : Finset (C₁.pi j hj₁).Idx} {X' : Finset (C₂.pi j hj₂).Idx}
    (hXX : ((C₁.pi j hj₁).unionSites X).image τ.map = (C₂.pi j hj₂).unionSites X') (hY : ((C₁.pi (j + D) h₁).unionSites (C₁.contractIter j D h₁ X) : Set (Site C₁.size)) ⊆ Y) :
    ((C₁.pi (j + D) h₁).unionSites (C₁.contractIter j D h₁ X)).image τ.map = (C₂.pi (j + D) h₂).unionSites (C₂.contractIter j D h₂ X') := by
  induction D with
  | zero => exact hXX
  | succ D ih =>
    have h3 : j + D ≤ C₁.k := (Nat.le_succ _).trans h₁
    have h4 : j + D ≤ C₂.k := (Nat.le_succ _).trans h₂
    have h5 := ih (fun i hi => hs i (hi.trans (Nat.lt_succ_self _))) ((pow_dvd_pow _ (Nat.add_le_add_left (Nat.le_succ _) _)).trans hd) h3 h4
      (Subset.trans (Finset.coe_subset.2 (unionSites_subset_meet (C₁.pi_side_dvd_pi_of_le (Nat.le_succ (j + D)) h₁) _)) hY)
    exact τ.meet_image (hs (j + D) (Nat.lt_succ_self _)) hd h3 h4 h₁ h₂ h5 hY

/-- The image of a domain in the set of a shift is a domain. -/
theorem LocalShift.exists_isConn_image (τ : LocalShift C₁.size C₂.size d Y) {i j : ℕ} (hij : j ≤ i + 1) (hs : SameScales D₁.toSeqDom D₂.toSeqDom i) (hd : C₁.L ^ (C₁.eM + i + 1) ∣ d)
    (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k) {X : Finset (C₁.pi j hj₁).Idx} (hX : Cubes.IsConn X) (hY : ((C₁.pi j hj₁).unionSites X : Set (Site C₁.size)) ⊆ Y) :
    ∃ X' : Finset (C₂.pi j hj₂).Idx, Cubes.IsConn X' ∧ ((C₁.pi j hj₁).unionSites X).image τ.map = (C₂.pi j hj₂).unionSites X' := by
  obtain ⟨B, hBc, hB, -⟩ := exists_cast_idx D₁.size_eq_N0 (C₁.pi j hj₁) (C₁.pi j hj₁) (stepGrid D₁.toSeqDom hj₁) (stepGrid D₁.toSeqDom hj₁) rfl rfl X
  set σ := τ.toGridMap D₁ D₂ i hd (X₀ := Site.cast D₁.size_eq_N0 '' Y) subset_rfl with hσ
  have h1 : ((stepGrid D₁.toSeqDom hj₁).unionSites B : Set (Site (SequenceAverages.N0 D₁.toSeqDom))) ⊆ Site.cast D₁.size_eq_N0 '' Y := hB.subset.trans (image_mono hY)
  obtain ⟨X', hXc, hX', -⟩ := exists_cast_idx D₂.size_eq_N0.symm (stepGrid D₂.toSeqDom hj₂) (stepGrid D₂.toSeqDom hj₂) (C₂.pi j hj₂) (C₂.pi j hj₂) rfl rfl (B.image (cubeφ σ j))
  refine ⟨X', hXc.2 (isConn_image_cubeφ σ hs hij hj₁ hj₂ h1 (hBc.2 hX)), (τ.toGridMap_image D₁ D₂ hd (X₀ := Site.cast D₁.size_eq_N0 '' Y) subset_rfl).1 ?_⟩
  rw [← hB, hX', Set.image_image]
  refine (image_unionSites σ hs hij hj₁ hj₂ h1).trans (Eq.symm ?_)
  exact (Set.image_congr fun x _ => Site.cast_cast_symm D₂.size_eq_N0 x).trans (Set.image_id _)

/-- **A domain which is collected into `X̂` corresponds to one which is collected into the image of `X̂`.** -/
theorem LocalShift.exists_collectedFrom {j D : ℕ} (hD : 1 ≤ D) (hs : ∀ i, i < j + D → SameScales D₁.toSeqDom D₂.toSeqDom i) (hd : C₁.L ^ (C₁.eM + (j + D)) ∣ d) (h₁ : j + D ≤ C₁.k) (h₂ : j + D ≤ C₂.k)
    (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k) (τ : LocalShift C₁.size C₂.size d Y) {F : Finset (C₁.pi (j + D) h₁).Idx} {F' : Finset (C₂.pi (j + D) h₂).Idx}
    (hY : ((C₁.pi (j + D) h₁).unionSites F : Set (Site C₁.size)) ⊆ Y) (hF : ((C₁.pi (j + D) h₁).unionSites F).image τ.map = (C₂.pi (j + D) h₂).unionSites F')
    {X : Finset (C₁.pi j hj₁).Idx} (hX : X ∈ C₁.collectedFrom j D h₁ F) :
    ∃ X' : Finset (C₂.pi j hj₂).Idx, X' ∈ C₂.collectedFrom j D h₂ F' ∧ ((C₁.pi j hj₁).unionSites X).image τ.map = (C₂.pi j hj₂).unionSites X' := by
  obtain ⟨hc, rfl⟩ := CubeSystem.mem_collectedFrom.1 hX
  obtain ⟨i, rfl⟩ : ∃ i, D = i + 1 := ⟨D - 1, (Nat.sub_add_cancel hD).symm⟩
  obtain ⟨X', hc', e⟩ := τ.exists_isConn_image (Nat.le_add_right j i |>.trans (Nat.le_succ _)) (hs (j + i) (Nat.lt_succ_self _)) hd hj₁ hj₂ hc
    (Subset.trans (Finset.coe_subset.2 (CubeSystem.unionSites_subset_contractIter h₁ X)) hY)
  exact ⟨X', CubeSystem.mem_collectedFrom.2 ⟨hc', unionSites_injective ((τ.contractIter_image hs hd h₁ h₂ hj₁ hj₂ e hY).symm.trans hF)⟩, e⟩

variable [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The collected sums of the `𝐑`-terms agree on two tori** at pairs at which the terms are defined. -/
theorem RTermFamily.collectedInto_shift (hS : SameSystem C₁ C₂) {j D m : ℕ} (h : j + D = m) (hm₁ : m ≤ C₁.k) (hm₂ : m ≤ C₂.k) (hj₁ : j ≤ C₁.k) (hj₂ : j ≤ C₂.k)
    (hs : ∀ i, i < m → SameScales D₁.toSeqDom D₂.toSeqDom i) {R : RTermFamily N (C₁.pi j hj₁)} {R' : RTermFamily N (C₂.pi j hj₂)} {dR : ℕ} (hR : R.Agrees R' dR) (hw : R.width ≤ 3) (hD : 2 ≤ D)
    (hdR : dR ∣ d) (hd : C₁.L ^ (C₁.eM + m) ∣ d) {F : Finset (C₁.pi m hm₁).Idx} {F' : Finset (C₂.pi m hm₂).Idx} (τ : LocalShift C₁.size C₂.size d ((C₁.pi m hm₁).unionSites F))
    (hF : ((C₁.pi m hm₁).unionSites F).image τ.map = (C₂.pi m hm₂).unionSites F') {q : PairOn N ((C₁.pi m hm₁).unionSites F)} {q' : PairOn N ((C₂.pi m hm₂).unionSites F')}
    (hq : q ∈ R.fullPairs ((C₁.pi m hm₁).unionSites F)) (hqq : τ.Corr q q') (z z') :
    R'.collectedInto h hm₂ F' q' z' = R.collectedInto h hm₁ F q z := by
  subst h
  have hF1 : (((C₁.pi (j + D) hm₁).unionSites F : Finset (Site C₁.size)) : Set (Site C₁.size)) ⊆ ((C₁.pi (j + D) hm₁).unionSites F : Finset (Site C₁.size)) := subset_rfl
  have hF2 : (((C₂.pi (j + D) hm₂).unionSites F' : Finset (Site C₂.size)) : Set (Site C₂.size)) = τ.map '' ((C₁.pi (j + D) hm₁).unionSites F : Finset (Site C₁.size)) := by
    rw [← hF, Finset.coe_image]
  -- the numbers of the points
  have hside : ∀ {C : CubeSystem} (hm : j + D ≤ C.k), (C.cells (j + D) hm).side ∣ (C.pi (j + D) hm).side := fun hm => pow_dvd_pow _ (Nat.le_add_left _ _)
  have hcard : F'.card = F.card := by
    have h1 := congrArg Finset.card hF
    rw [Finset.card_image_of_injOn τ.injOn, card_unionSites, card_unionSites, CubeSystem.pi_side, CubeSystem.pi_side, CubeSystem.M, CubeSystem.M, hS.L, hS.eM] at h1
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.mul_pos (pow_pos C₁.L_pos _) (pow_pos C₁.L_pos _)) 4) h1).symm
  have hpts : ((C₂.cells (j + D) hm₂).pointsIn ((C₂.pi (j + D) hm₂).unionSites F')).card = ((C₁.cells (j + D) hm₁).pointsIn ((C₁.pi (j + D) hm₁).unionSites F)).card := by
    rw [card_pointsIn_unionSites (hside hm₂), card_pointsIn_unionSites (hside hm₁), hcard]
    show F.card * (C₂.L ^ (C₂.eM + (j + D)) / C₂.L ^ (j + D)) ^ 4 = F.card * (C₁.L ^ (C₁.eM + (j + D)) / C₁.L ^ (j + D)) ^ 4
    rw [hS.L, hS.eM]
  -- the domains
  have hto : ∀ X ∈ C₁.collectedFrom j D hm₁ F, ∃ X' ∈ C₂.collectedFrom j D hm₂ F', ((C₁.pi j hj₁).unionSites X).image τ.map = (C₂.pi j hj₂).unionSites X' := fun X hX =>
    τ.exists_collectedFrom (D₁ := D₁) (D₂ := D₂) (one_le_two.trans hD) hs hd hm₁ hm₂ hj₁ hj₂ hF1 hF hX
  have hfrom : ∀ X' ∈ C₂.collectedFrom j D hm₂ F', ∃ X ∈ C₁.collectedFrom j D hm₁ F, ((C₁.pi j hj₁).unionSites X).image τ.map = (C₂.pi j hj₂).unionSites X' := fun X' hX' => by
    obtain ⟨X, hX, e⟩ := τ.symm.exists_collectedFrom (D₁ := D₂) (D₂ := D₁) (one_le_two.trans hD) (fun i hi => (hs i hi).symm) (by rw [hS.L, hS.eM]; exact hd) hm₂ hm₁ hj₂ hj₁ hF2.subset
      (τ.symm_image hF1 hF) hX'
    refine ⟨X, hX, τ.image_of_symm_image (Subset.trans (Finset.coe_subset.2 ?_) hF2.subset) e⟩
    obtain ⟨-, rfl⟩ := CubeSystem.mem_collectedFrom.1 hX'
    exact CubeSystem.unionSites_subset_contractIter hm₂ X'
  choose! f hf hfi using hto
  refine congrArg₂ (· * ·) (congrArg (fun a : ℕ => (a : ℂ)⁻¹) hpts) (Finset.sum_bij (fun X _ => f X) hf (fun X hX X₂ hX₂ e => ?_) (fun X' hX' => ?_) fun X hX => ?_).symm
  · have h1 : ∀ X ∈ C₁.collectedFrom j D hm₁ F, ((C₁.pi j hj₁).unionSites X : Set (Site C₁.size)) ⊆ (C₁.pi (j + D) hm₁).unionSites F := fun X hX => by
      obtain ⟨-, rfl⟩ := CubeSystem.mem_collectedFrom.1 hX
      exact Finset.coe_subset.2 (CubeSystem.unionSites_subset_contractIter hm₁ X)
    have h2 : ((C₁.pi j hj₁).unionSites X).image τ.map = ((C₁.pi j hj₁).unionSites X₂).image τ.map := (hfi X hX).trans ((congrArg _ e).trans (hfi X₂ hX₂).symm)
    exact unionSites_injective ((τ.symm_image (h1 X hX) rfl).symm.trans ((congrArg _ h2).trans (τ.symm_image (h1 X₂ hX₂) rfl)))
  · obtain ⟨X, hX, e⟩ := hfrom X' hX'
    exact ⟨X, hX, unionSites_injective ((hfi X hX).symm.trans e)⟩
  · obtain ⟨hc, e⟩ := CubeSystem.mem_collectedFrom.1 hX
    obtain ⟨hc', e'⟩ := CubeSystem.mem_collectedFrom.1 (hf X hX)
    have hsX : R.sites X ⊆ (C₁.pi (j + D) hm₁).unionSites F := e ▸ CubeSystem.unionSites_enlargeIter_subset_contractIter (Or.inr ⟨hw, hD⟩) hm₁ X
    have hsX' : R'.sites (f X) ⊆ (C₂.pi (j + D) hm₂).unionSites F' := e' ▸ CubeSystem.unionSites_enlargeIter_subset_contractIter (Or.inr ⟨hR.width.trans_le hw, hD⟩) hm₂ (f X)
    rw [R.valueOn_eq hsX, R'.valueOn_eq hsX']
    exact ((hR.agree X (Cubes.mem_domains.2 hc) (f X) (Cubes.mem_domains.2 hc') (τ.restrict (Finset.coe_subset.2 hsX) hdR) (hfi X hX) (q.restrict hsX) (q'.restrict hsX')
      fun μ x hb hb' => hqq μ x (bondsIn_mono hsX hb) (bondsIn_mono hsX' hb')).2 (hq X hc hsX)).symm

end Shift

end CoreLean.WilsonLoop

end
