module

public import CoreLean.WilsonLoop.Core.TermActionCut
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.StepBoundaryValues

@[expose] public section

/-!
# The blocks of the bonds of the boundary fields

Core, `lem:boundary-transport`, with `FINDINGS.md`, F641: the bonds of `𝖲_i` are bonds of `T^{(i-1)}` with an end in `Ω_i` and none in `Ω_{i+1}`. Each end lies in a block of the
sequence of the label, of the order `i` if the end lies in `Ω_i` and of the order `i - 1` if it does not, and the block contains the block of the order `i - 1` of the end.

* `Label.mem_Ω_of_near`: a site near `Ω_{j+1}` lies in `Ω_j`.
* `Label.Formation.notMem_Λ_of_mem_boundaryBonds`: the ends do not lie in `Λ_i`.
* `Label.Formation.exists_bondBlocks`: the two blocks (`BondBlocks`), with their ends, in the support of the label.
-/

open Set

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages BlockFormDirichlet BlockFormDirichlet.LayerBump RetainedGauge RetainedVariational RetainedUnit Blocks Cubes CubeGrid

variable {C : CubeSystem}

namespace Label

/-- A site at the distance at most `L^i` from `Ω_{i+1}` lies in `Ω_i`. -/
theorem mem_Ω_of_near {n : ℕ} (ℓ : Label C n) {i : ℕ} (hin : i + 1 ≤ n) {x y : Site C.size} (hy : y ∈ ℓ.Ω (i + 1)) (hxy : dinf x y ≤ C.L ^ i) : x ∈ ℓ.Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ℓ.Ω_zero]
    exact Finset.mem_univ _
  · by_contra hx
    have h1 := ℓ.sep i hi hin x (Finset.mem_compl.2 hx) y hy
    have h2 : C.L ^ i ≤ 27 * C.M * C.L ^ i := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _))
    omega

/-- **The ends of a bond of `𝖲_i` do not lie in `Λ_i`.** -/
theorem Formation.ends_notMem_Λ (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} {b : Fin 4 × Site C.size} (hb : b ∈ f.boundaryBonds i) :
    b.2 ∉ ℓ.Λ i ∧ b.2 + C.L ^ (i - 1) • unit _ b.1 ∉ ℓ.Λ i := by
  have hdist : ∀ {b : Fin 4 × Site C.size}, ∀ {m : ℕ} {ℓ' : Label C m} (f' : ℓ'.Formation), b ∈ f'.boundaryBonds i → dinf b.2 (b.2 + C.L ^ (i - 1) • unit _ b.1) ≤ C.L ^ (i - 1) := by
    intro b m ℓ' f' hb
    obtain ⟨-, -, h3, b', -, rfl⟩ := f'.exists_of_mem_boundaryBonds hb
    have e2 : (C.fineBond (i - 1) h3 b').2 + C.L ^ (i - 1) • unit _ (C.fineBond (i - 1) h3 b').1 = (C.cells (i - 1) h3).centre (b'.2 + unit _ b'.1) := by
      refine Eq.trans ?_ (centre_add_unit_eq (C.cells (i - 1) h3) b'.2 b'.1).symm
      rw [C.cells_side (i - 1) h3]
      rfl
    rw [e2]
    exact ((C.cells (i - 1) h3).dinf_centre_add_unit_le b'.2 b'.1).trans_eq (C.cells_side (i - 1) h3)
  induction f with
  | zero => exact absurd hb (Set.notMem_empty _)
  | @step n ℓ f hk σ hLR ih =>
    by_cases hi : i = n + 1
    · subst hi
      rw [Formation.boundaryBonds_step_self] at hb
      have h1 := hb
      rw [boundaryBonds_of_one_le _ (Nat.succ_pos n) hk] at h1
      obtain ⟨b', -, rfl⟩ := h1.2
      obtain ⟨h2, h3⟩ := centre_mem_boundaryRegion_of_mem_boundaryBonds hM hb
      have e2 : (C.fineBond n (Nat.le_of_succ_le hk) b').2 + C.L ^ n • unit _ (C.fineBond n (Nat.le_of_succ_le hk) b').1 =
          (C.cells n (Nat.le_of_succ_le hk)).centre (b'.2 + unit _ b'.1) := by
        refine Eq.trans ?_ (centre_add_unit_eq (C.cells n (Nat.le_of_succ_le hk)) b'.2 b'.1).symm
        rw [C.cells_side n (Nat.le_of_succ_le hk)]
        rfl
      exact ⟨(mem_boundaryRegion.1 h2).2, fun h => (mem_boundaryRegion.1 h3).2 (e2 ▸ h)⟩
    · rw [Formation.boundaryBonds_step_of_ne f hk σ hLR hi] at hb
      rw [step_Λ_of_ne σ hLR hi]
      exact ih hb
  | @operation n ℓ f ρ hLR ih =>
    obtain ⟨h1, h2⟩ := ih hb.1
    obtain ⟨i1, i2, -⟩ := f.exists_of_mem_boundaryBonds hb.1
    have hZ : ∀ {x}, x ∉ ℓ.Λ i → x ∈ ℓ.Z n := fun hx => Finset.mem_compl.2 fun h => hx (ℓ.Λ_anti i2 h)
    -- the second end lies outside the treated components
    have h3 : b.2 + C.L ^ (i - 1) • unit _ b.1 ∉ ρ.region := fun h => by
      have h4 := ρ.distGE_region _ h _ (Finset.mem_sdiff.2 ⟨hZ h1, hb.2⟩)
      have h5 := (dinf_comm _ _).trans_le (hdist f hb.1)
      have h6 : C.L ^ (i - 1) < C.L ^ n := Nat.pow_lt_pow_right (by have := C.odd_L; have := C.one_lt_L; omega) (by omega)
      have h7 : C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
      omega
    have key : ∀ {x}, x ∉ ℓ.Λ i → x ∉ ρ.region → x ∉ (ℓ.rLabel ρ hLR).Λ i := fun {x} hx hx' h => by
      rcases i2.lt_or_eq with hlt | rfl
      · rw [rLabel_Λ_of_lt ρ hLR hlt, Finset.mem_union] at h
        exact h.elim hx hx'
      · rw [rLabel_Λ_self, Finset.mem_union] at h
        exact h.elim hx fun h => hx' (ρ.firstRegion_subset_region h)
    exact ⟨key h1 hb.2, key h2 h3⟩

/-- The block of the sequence at a site which lies in `Ω_i` and not in `Ω_{i+2}`: its order is `i` or `i + 1`, it contains the block of the order `i` of the site, and it lies in the
support if the site does. -/
theorem exists_block {n : ℕ} (ℓ : Label C n) {i : ℕ} (hi : i ≤ C.k) (hn : 1 ≤ n) {x : Site C.size} (h1 : x ∈ ℓ.Ω i) (h2 : x ∉ ℓ.Ω (i + 2)) (hW : x ∈ ℓ.support) :
    ∃ p : BPt ℓ.toDomainSeq.toSeqDom, (p.val.1 = i + 1 ∨ p.val.1 = i) ∧
      (∀ z : Site C.size, (C.cells i hi).cubeOf z = (C.cells i hi).cubeOf x → ℓ.toDomainSeq.toSeqDom.ef (z.cast ℓ.toDomainSeq.size_eq_N0) ∈ ℓ.toDomainSeq.toSeqDom.Δy p.val) ∧
      ∀ z : Site C.size, ℓ.toDomainSeq.toSeqDom.ef (z.cast ℓ.toDomainSeq.size_eq_N0) ∈ ℓ.toDomainSeq.toSeqDom.Δy p.val → z ∈ ℓ.support := by
  set D := ℓ.toDomainSeq with hD
  have hs := D.determiningBlockOfFine_scale x
  have i1 : i ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff x i).1 (Finset.mem_coe.2 h1)
  have i2 : D.toDomSeq.sc x < i + 2 := by
    by_contra h
    exact h2 (Finset.mem_coe.1 ((D.toDomSeq.mem_iff x (i + 2)).2 (not_lt.1 h)))
  refine ⟨determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0), by omega, fun z hz => ?_, fun z hz => ?_⟩
  · refine (D.ef_mem_Δy_determiningBlockOfFine_iff z x).2 ?_
    have hdvd := C.cells_side_dvd_cells hi (D.toDomSeq.sc_le x) i1
    rw [← CubeGrid.parent_cubeOf hdvd z, hz, CubeGrid.parent_cubeOf hdvd x]
  · have e := (D.ef_mem_Δy_determiningBlockOfFine_iff z x).1 hz
    rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h0 | h0
    · -- a block of the order `0` is a point
      have key : ∀ (m : ℕ) (hm : m ≤ C.k), m = 0 → (C.cells m hm).cubeOf z = (C.cells m hm).cubeOf x → z = x := by
        rintro m hm rfl h
        rw [← C.centre_cubeOf_zero z, ← C.centre_cubeOf_zero x]
        exact congrArg _ h
      exact key _ _ h0 e ▸ hW
    · refine ℓ.Ω_one_subset_support hn (ℓ.toDomainSeq.Ω_anti h0 ?_)
      have h3 : D.toSeqDom.ef (z.cast D.size_eq_N0) ∈ D.toSeqDom.Ω (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).val.1 :=
        RetainedSmallField.Δy_subset_Ω_of_det D.toSeqDom _ hz
      rw [hs, D.ef_eq_emb, Site.cast_symm_cast] at h3
      exact D.emb_mem_toSeqDom_Ω.1 h3

/-- **The two blocks of a bond of `𝖲_{i+1}`** (`lem:boundary-transport`), on the lattice of the sequence of the label: the record of the bond is the site of its first end, the
two blocks contain the ends, and they lie in the support. -/
theorem Formation.exists_bondBlocks (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {T : SeqDom} (hT : T = ℓ.toDomainSeq.toSeqDom)
    (e₀ : C.size = SequenceAverages.N0 T) {i : ℕ} {μ : Fin 4} {x : Site C.size} (hx : (μ, x) ∈ f.boundaryBonds (i + 1)) :
    SFCov.ups (hS T) T.mT T.k i (crd T i (T.ef (x.cast e₀))) = x.cast e₀ ∧ ∃ p₁ p₂ : BPt T, BondBlocks T i p₁ p₂ μ (crd T i (T.ef (x.cast e₀))) ∧
      T.ef (x.cast e₀) ∈ T.Δy p₁.val ∧ T.ef ((x + C.L ^ i • unit _ μ).cast e₀) ∈ T.Δy p₂.val ∧ ∀ z : Site C.size, z.cast e₀ ∈ twoBlocks T p₁ p₂ → z ∈ ℓ.support := by
  subst hT
  set D := ℓ.toDomainSeq with hD
  obtain ⟨-, hin, hi, b', hb', he⟩ := f.exists_of_mem_boundaryBonds hx
  change i ≤ C.k at hi
  obtain ⟨hW1, hW2⟩ := f.ends_mem_support hx
  obtain ⟨hΛ1, hΛ2⟩ := f.ends_notMem_Λ hM hx
  change b' ∈ C.bondsMeeting i hi (ℓ.Ω (i + 1)) at hb'
  change C.fineBond i hi b' = (μ, x) at he
  obtain ⟨μ', y⟩ := b'
  obtain rfl : μ' = μ := congrArg Prod.fst he
  have hxy : (C.cells i hi).centre y = x := congrArg Prod.snd he
  have hside : (C.cells i hi).side = C.L ^ i := C.cells_side i hi
  have hxy' : x + C.L ^ i • unit _ μ' = (C.cells i hi).centre (y + unit _ μ') := by
    refine Eq.trans ?_ (centre_add_unit_eq (C.cells i hi) y μ').symm
    rw [hside, hxy]
  have hd : dinf x (x + C.L ^ i • unit _ μ') ≤ C.L ^ i := by
    rw [hxy', ← hxy]
    exact ((C.cells i hi).dinf_centre_add_unit_le y μ').trans_eq hside
  have hself : ∀ q : Site C.size, dinf q q ≤ C.L ^ i := fun q => by rw [dinf_self]; exact Nat.zero_le _
  -- both ends lie in `Ω_i`
  have hΩ : x ∈ ℓ.Ω i ∧ x + C.L ^ i • unit _ μ' ∈ ℓ.Ω i := by
    rcases Scales.mem_bondsMeeting.1 hb' with h | h
    · rw [hxy] at h
      exact ⟨ℓ.mem_Ω_of_near hin h (hself _), ℓ.mem_Ω_of_near hin h ((dinf_comm _ _).trans_le hd)⟩
    · replace h : x + C.L ^ i • unit _ μ' ∈ ℓ.Ω (i + 1) := hxy' ▸ h
      exact ⟨ℓ.mem_Ω_of_near hin h hd, ℓ.mem_Ω_of_near hin h (hself _)⟩
  obtain ⟨p₁, a1, a2, a3⟩ := ℓ.exists_block hi ((Nat.succ_pos i).trans_le hin) hΩ.1 (fun h => hΛ1 (ℓ.Ω_succ_subset_Λ _ h)) hW1
  obtain ⟨p₂, b1, b2, b3⟩ := ℓ.exists_block hi ((Nat.succ_pos i).trans_le hin) hΩ.2 (fun h => hΛ2 (ℓ.Ω_succ_subset_Λ _ h)) hW2
  have hef : ∀ w : Site C.size, D.toSeqDom.ef (w.cast e₀) = C.emb w := fun w => by rw [D.ef_eq_emb]; exact congrArg C.emb (Site.cast_symm_cast _ w)
  have hcrd : crd D.toSeqDom i (D.toSeqDom.ef (x.cast e₀)) = y.cast (D.cellNum_eq_nn hi) := by
    rw [hef, ← hxy]
    exact D.crd_emb_centre hi _
  have hbl : ∀ (y' : Site (C.cellNum i)) (w : Site (SequenceAverages.N0 D.toSeqDom)), w ∈ blockN D.toSeqDom i (y'.cast (D.cellNum_eq_nn hi)) →
      ∃ w' : Site C.size, w'.cast e₀ = w ∧ (C.cells i hi).cubeOf w' = y' := fun y' w hw => by
    obtain ⟨w', rfl⟩ := Site.cast_surjective e₀ w
    refine ⟨w', rfl, CubeGrid.mem_sites.1 ((C.emb_mem_cell_centre_iff (he := by omega)).1 (Metric.mem_closedBall.2 ?_))⟩
    have h1 : dist (D.toSeqDom.ef (w'.cast e₀)) (levelPoint D.toSeqDom i (y'.cast (D.cellNum_eq_nn hi))) ≤ sp C.L C.k i / 2 := hw
    rwa [hef, D.levelPoint_cast hi y'] at h1
  have hcube : (C.cells i hi).cubeOf x = y := by rw [← hxy]; exact (C.cells i hi).cubeOf_centre y
  have hcube' : (C.cells i hi).cubeOf (x + C.L ^ i • unit _ μ') = y + unit _ μ' := by rw [hxy']; exact (C.cells i hi).cubeOf_centre _
  refine ⟨?_, p₁, p₂, ⟨hin.trans ℓ.ord_le, a1, b1, fun w hw => ?_, fun w hw => ?_⟩, a2 x rfl, b2 _ rfl, fun z hz => hz.elim (a3 z) (b3 z)⟩
  · rw [hcrd]
    refine GridMaps.ef_inj ?_
    rw [hef, ← hxy, ← D.levelPoint_cast hi y]
    exact levelPoint_ups D.toSeqDom hi _
  · rw [hcrd] at hw
    obtain ⟨w', rfl, h1⟩ := hbl _ w hw
    exact a2 w' (h1.trans hcube.symm)
  · rw [hcrd, ← Site.cast_add_unit (D.cellNum_eq_nn hi) y μ'] at hw
    obtain ⟨w', rfl, h1⟩ := hbl _ w hw
    exact b2 w' (h1.trans hcube'.symm)

end Label

end CoreLean.WilsonLoop

end
