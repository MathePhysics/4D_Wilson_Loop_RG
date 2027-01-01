module

public import CoreLean.PolarisationDecayGeom
public import CoreLean.StepActGeom
public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.WilsonLoop.Core.TwoRunFamilies

/-!
# The sum of the defects of two close walk families

In the torus setting the difference of the operators with parameters of two runs is the sum of the
defects of the terms (`HasDefectBounds.hasSum_defect`).  This file bounds the block norms of this
sum, and the sum of the exponential factors over the points of the determining set.

## Main definitions

* `defectCount`: the bound of the number of pairs `(□, r)` whose enlarged cube `□̃^{r+5}` contains a
  given site (the number `N'_𝒟` in the proof of Supplement `lem:two-run-parameter-operators`).

## Main statements

* `WalkFamilies.card_cubes_dist_le`: the count of the cubes of one scale with centres near a site.
* `HasDefectBounds.blk_le_of_hasSum`: the block bound of the sum of the defects, with half of the
  rate of the families.
* `Lattices.SeqDom.IsFull.sum_exp_neg_dF_le`: `Σ_y e^{-δ d(x, y)}` over the points of `𝐁` is bounded
  by a number which depends on `δ` only.

## Implementation notes

* The defects are supported on the cubes `□̃^{r+5}`, and the terms of one family on `□̃^{r+4}`.  The
  count `card_pointKeys_le` for the latter allows domains with several layers.  In the torus setting
  all cubes of the walks have the scale `n`, and the count needs no condition on the separation.

## References

* Supplement `def:two-run-families`, `lem:two-run-parameter-operators`.
* Core `lem:walk-expansion-parameters`(i), `lem:parameter-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages SFBounds WalkBridge
  WalkLocal WalkFamilies

/-! ### Full sequences -/

namespace Lattices.SeqDom

variable {S : SeqDom} {n : ℕ}

/-- A sequence with `Ω_j = 𝕋` for `j ≤ n` and `Ω_{n+1} = ∅` is full of the order `n`. -/
theorem isFull_of_eq_univ (h : ∀ j ≤ n, S.Ω j = Set.univ) (h' : S.Ω (n + 1) = ∅) : S.IsFull n := by
  intro j
  split_ifs with hj
  · exact h j hj
  · exact Set.subset_empty_iff.1 (h' ▸ S.Ω_anti (by omega))

/-- **The sum of `e^{-δ d(x, y)}` over the points of `𝐁`** of a full sequence is bounded by a number
which depends on `δ` only: the points are those of `T^{(n)}`, and `d(x, y) ≥ |x - y|_∞ / a_n`. -/
theorem IsFull.sum_exp_neg_dF_le (h : S.IsFull n) {δ : ℝ} (hδ : 0 < δ)
    (x : Site (SequenceAverages.N0 S)) :
    ∑ y : Bp S, Real.exp (-(δ * S.dF x y.1)) ≤
      Real.exp (2 * δ) * (2 / (1 - Real.exp (-(δ / 4)))) ^ 4 := by
  have hTL (y : Bp S) : S.ef y.1 ∈ S.TL n :=
    (inLat_iff S.Lpos (SequenceAverages.N0_eq S) y.1).1
      (h.sc_eq y.1 ▸ (S.mem_detB_iff_inLat y.1).1 y.2)
  have hsp : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
  -- The point of the determining set next to `x`.
  let x₀ : Bp S := ⟨SmallFieldBlocks.bc S.toDomSeq x, bc_mem_detB S x⟩
  let F (z : Site (nn (hS S) S.mT S.k n)) : ℝ :=
    Real.exp (-(δ * (dist (RetainedGauge.levelPoint S n z) (S.ef x₀.1) / sp S.L S.k n)))
  have hterm (y : Bp S) :
      Real.exp (-(δ * S.dF x y.1)) ≤ Real.exp (2 * δ) * F (crd S n (S.ef y.1)) := by
    have h₁ := dF_ge_dist S (h.Ω_eq_empty_of_lt n.lt_succ_self) y.1 x₀.1
    have h₂ := S.dF_triangle y.1 x x₀.1
    have h₃ : S.dF x x₀.1 ≤ 2 := dF_bc_le S x
    rw [S.dF_comm y.1 x] at h₂
    simp only [F]
    rw [RetainedGauge.levelPoint_crd S h.le_k (hTL y), ← Real.exp_add, Real.exp_le_exp]
    have h₄ : dist (S.ef y.1) (S.ef x₀.1) / sp S.L S.k n ≤ S.dF x y.1 + 2 := by
      rw [div_le_iff₀' hsp]
      exact h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hsp.le)
    nlinarith
  have hinj : Function.Injective fun y : Bp S ↦ crd S n (S.ef y.1) := fun y y' hyy' ↦ by
    have := congrArg (RetainedGauge.levelPoint S n) hyy'
    simp only [RetainedGauge.levelPoint_crd S h.le_k (hTL _)] at this
    exact Subtype.ext (emb_injective S.Lpos (SequenceAverages.N0_eq S) this)
  calc ∑ y : Bp S, Real.exp (-(δ * S.dF x y.1))
      ≤ ∑ y : Bp S, Real.exp (2 * δ) * F (crd S n (S.ef y.1)) := Finset.sum_le_sum fun y _ ↦ hterm y
    _ = Real.exp (2 * δ) * ∑ z ∈ Finset.univ.map ⟨_, hinj⟩, F z := by
        rw [← Finset.mul_sum, Finset.sum_map]; rfl
    _ ≤ Real.exp (2 * δ) * ∑ z, F z := by
        gcongr
        exact Finset.subset_univ _
    _ ≤ _ := by
        gcongr
        exact RetainedSmallField.lattice_exp_sum S h.le_k (hTL x₀) hδ

end Lattices.SeqDom

/-! ### The count of the cubes near a site -/

namespace WalkFamilies

open PartitionUnity

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

open Classical in
/-- **The cubes of one scale near a site**: at most `K⁴` cubes of the scale `i` have their centre
within `ρ M_w a_i` of `x`, for `2ρ < K`. -/
theorem card_cubes_dist_le (x : Site (SequenceAverages.N0 S)) (i : ℕ) {ρ : ℝ} {K : ℕ}
    (hK : 2 * ρ < K) :
    (Finset.univ.filter fun q : Cube S hM hR ↦
      (q.1 : ℕ) = i ∧ dist (S.ef x) (cubeC hM hR (q := q)) ≤ ρ * sM S i).card ≤ K ^ 4 := by
  let T := WalkBridge.toScales S hM hR
  by_cases hi : i < S.k + 1
  swap
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q _ hq ↦ ?_)).trans_le
      (Nat.zero_le _)
    exact hi (hq.1 ▸ q.1.2)
  let j : Fin (T.k + 1) := ⟨i, hi⟩
  have : NeZero (T.P j) := ⟨by have := T.hP2 j; omega⟩
  let C (μ : Fin 4) : Finset (ZMod (T.P j)) :=
    Finset.univ.filter fun m ↦ |rep T.hℓ (WalkBridge.lift S x μ - corner (T.s j) m)| ≤ ρ * T.s j
  have hC (μ : Fin 4) : (C μ).card ≤ K :=
    card_grid_corners_le T.hℓ (T.s_pos j) (T.hP' j) (by
      rwa [← mul_assoc, mul_div_cancel_right₀ _ (T.s_pos j).ne'])
  have hsub : (Finset.univ.filter fun q : Cube S hM hR ↦
      (q.1 : ℕ) = i ∧ dist (S.ef x) (cubeC hM hR (q := q)) ≤ ρ * sM S i) ⊆
      (Fintype.piFinset C).image fun m ↦ (⟨j, m⟩ : Cube S hM hR) := by
    rintro ⟨j', m⟩ hq
    obtain ⟨hj, hd⟩ := (Finset.mem_filter.1 hq).2
    obtain rfl : j' = j := Fin.ext hj
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun μ ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    refine (le_dT T.hℓ (WalkBridge.lift S x) (cen (T.s j) m) μ).trans ?_
    rw [dT_eq]
    exact (dist_eq_norm (S.ef x) _).symm.trans_le hd
  calc _ ≤ (Fintype.piFinset C).card := (Finset.card_le_card hsub).trans Finset.card_image_le
    _ = ∏ μ, (C μ).card := Fintype.card_piFinset _
    _ ≤ ∏ _μ : Fin 4, K := Finset.prod_le_prod fun μ _ ↦ hC μ
    _ = K ^ 4 := by simp

/-- **The cubes of the walks of a full sequence of the order `n` have the scale `n`.** -/
theorem _root_.CoreLean.Lattices.SeqDom.IsFull.cube_scale_eq {n : ℕ} (h : S.IsFull n)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : (q.1 : ℕ) = n := by
  refine (cube_scale_le hD (h.Ω_eq_empty_of_lt n.lt_succ_self) hq).antisymm ?_
  obtain ⟨ε, -, hsub, -⟩ := hq
  by_contra! hlt
  refine hsub fun y _ ↦ ?_
  change projT (ellT S.L S.mT) y ∈ S.Ω ((q.1 : ℕ) + 1)
  rw [h.Ω_eq_univ_of_le hlt]
  exact Set.mem_univ _

end WalkFamilies

/-! ### The sum of the defects -/

namespace WilsonLoop

/-- **The number `N'_𝒟`** of Supplement `lem:two-run-parameter-operators`: a bound of the number of
pairs `(□, r)`, `r ≤ R_W`, whose enlarged cube `□̃^{r+5}` contains a given site, in the torus
setting. -/
def defectCount (RW : ℕ) : ℝ := (RW + 1) * (2 * RW + 13) ^ 4

theorem defectCount_nonneg (RW : ℕ) : 0 ≤ defectCount RW := by unfold defectCount; positivity

variable {N : ℕ} {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW RW' : ℕ}
  {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] {IA IB : Type} {κ₁ : ObjKind (N := N) (S := sh.fine) F₁}
  {κ₂ : ObjKind (N := N) (S := A) E₂} {π₁ : F₁ → E₁} {π₂ : F₂ → E₂}
  {Y : Set (Tor (ellT A.L A.mT))} {ωA : IA → RWalk hD RW} {KA : IA → Quad A N → E₁ →L[ℂ] E₂}
  {ωB : IB → RWalk hD' RW'} {KB : IB → Quad sh.fine N → F₁ →L[ℂ] F₂} {ΦA : Quad A N}
  {ΦB : Quad sh.fine N} {p : ℤ} {B ε δ : ℝ} {e : IA ≃ IB} {b : IA → ℝ}

namespace HasDefectBounds

variable (h : HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ωA KA ωB KB ΦA ΦB p B ε δ e b)
include h

/-- (W3) at the empty set: `B ≥ 0`. -/
theorem majorant_nonneg : 0 ≤ B := by simpa using h.majorant ⟨0, 0⟩ 0 ∅ (by simp)

/-- The bounds of the defects with a larger number `ε`. -/
theorem mono {ε' : ℝ} (hκ₁ : κ₁.IsBlockNorm) (hε : ε ≤ ε') :
    HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ωA KA ωB KB ΦA ΦB p B ε' δ e b where
  __ := h
  bound ι hX f y z hz hy := by
    refine (h.bound ι hX f y z hz hy).trans ?_
    have := h.nonneg ι
    have := (vectorBlockSpacing_pos A y.1).le
    gcongr
    exact Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg ΦB.U f y')

open Classical in
/-- **(W3) summed over the first cubes `□̃^{r+5}` containing a site**, for finitely many walks in
the torus setting. -/
theorem sum_bound_le {n : ℕ} (hA : A.IsFull n) (x : Site (SequenceAverages.N0 A)) (T : Finset IA)
    (hT : ∀ ι ∈ T, x ∈ enl (ωA ι).first.1 ((ωA ι).first.2 + 5)) :
    ∑ ι ∈ T, b ι ≤ defectCount RW * B := by
  let Q : Finset (Cube A hM hR) := Finset.univ.filter fun q ↦
    (q.1 : ℕ) = n ∧ dist (A.ef x) (cubeC hM hR (q := q)) ≤ ((RW : ℝ) + 6) * sM A n
  have hkey : ∀ ι ∈ T, (ωA ι).key ∈ Q ×ˢ (Finset.univ : Finset (Fin (RW + 1))) := by
    intro ι hι
    obtain ⟨hq, hr⟩ := (ωA ι).mem _ (ωA ι).first_mem
    have hn := hA.cube_scale_eq hD hq
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hn, ?_⟩,
      Finset.mem_univ _⟩
    have hx : dist (A.ef x) (cubeC hM hR (q := (ωA ι).first.1)) ≤
        ((((ωA ι).first.2 + 5 : ℕ) : ℝ) + 1) * sM A (ωA ι).first.1.1 := hT ι hι
    have hr' : ((ωA ι).first.2 : ℝ) ≤ RW := by exact_mod_cast hr
    rw [hn] at hx
    refine hx.trans (mul_le_mul_of_nonneg_right ?_ (sM_pos n).le)
    push_cast
    linarith
  have hcard : ((Q ×ˢ (Finset.univ : Finset (Fin (RW + 1)))).card : ℝ) ≤ defectCount RW := by
    have hQ : Q.card ≤ (2 * RW + 13) ^ 4 :=
      card_cubes_dist_le x n (by push_cast; linarith)
    have : (Q.card : ℝ) ≤ (2 * RW + 13) ^ 4 := by exact_mod_cast hQ
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, defectCount, mul_comm]
    push_cast
    gcongr
  rw [← Finset.sum_fiberwise_of_maps_to hkey]
  calc _ ≤ ∑ _k ∈ Q ×ˢ (Finset.univ : Finset (Fin (RW + 1))), B :=
        Finset.sum_le_sum fun k _ ↦ h.majorant k.1 k.2 _ fun ι hι ↦ by
          rw [← (Finset.mem_filter.1 hι).2]; rfl
    _ = (Q ×ˢ (Finset.univ : Finset (Fin (RW + 1)))).card * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ defectCount RW * B := mul_le_mul_of_nonneg_right hcard h.majorant_nonneg

open Classical in
/-- **The bound of a term of the sum of the defects** (Supplement, the proof of
`lem:two-run-parameter-operators`): the parameter of the walk takes half of the rate. -/
theorem blk_smul_defect_le (hκ₂ : κ₂.IsBlockNorm) (hε : 0 ≤ ε) (hδ : 0 < δ) {m n : ℕ}
    (hB : ParamSetting sh.fine RW' m (n + 1)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hδM : 2 ^ 14 * κ ≤ δ * (A.L : ℝ) ^ m) {Yc : Set (Tor (ellT A.L A.mT))}
    {s : Tor (ellT A.L A.mT) → ℂ}
    (hs : ∀ c ∈ paramCubes (S := A) m n Yc, ‖s c‖ ≤ Real.exp κ) (ι : IA)
    (hX : walkParam (S := A) m n Yc s (ωA ι) ≠ 0 → (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y) {f : F₁}
    (hf : ∀ y, 0 ≤ κ₁.blk ΦB.U f y) (y : Bp A) (z : Bp sh.fine) (hz : sh.fine.ef z.1 = A.ef y.1) :
    κ₂.blk ΦA.U (walkParam (S := A) m n Yc s (ωA ι) •
        (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f))) y ≤
      (if y.1 ∈ enl (ωA ι).first.1 ((ωA ι).first.2 + 5) then b ι else 0) *
        (Real.exp (16 * κ) * ε * vectorBlockSpacing A y.1 ^ p *
          ∑ y' : Bp sh.fine, Real.exp (-(δ / 2 * sh.fine.dF z.1 y'.1)) * κ₁.blk ΦB.U f y') := by
  have ha : 0 ≤ vectorBlockSpacing A y.1 ^ p := (zpow_pos (vectorBlockSpacing_pos A y.1) p).le
  have hb := h.nonneg ι
  have hS : 0 ≤ ∑ y' : Bp sh.fine,
      Real.exp (-(δ / 2 * sh.fine.dF z.1 y'.1)) * κ₁.blk ΦB.U f y' :=
    Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (hf y')
  have hR : 0 ≤ (if y.1 ∈ enl (ωA ι).first.1 ((ωA ι).first.2 + 5) then b ι else 0) *
      (Real.exp (16 * κ) * ε * vectorBlockSpacing A y.1 ^ p *
        ∑ y' : Bp sh.fine, Real.exp (-(δ / 2 * sh.fine.dF z.1 y'.1)) * κ₁.blk ΦB.U f y') :=
    mul_nonneg (by split_ifs <;> positivity) (by positivity)
  rw [hκ₂.smul]
  set w := walkParam (S := A) m n Yc s (ωA ι)
  by_cases h0 : w = 0
  · rwa [h0, norm_zero, zero_mul]
  by_cases hy : y.1 ∈ enl (ωA ι).first.1 ((ωA ι).first.2 + 5)
  swap
  · rwa [h.vanishes_first ι (hX h0) f y hy, mul_zero]
  have hw (y' : Bp sh.fine) : ‖w‖ * Real.exp (-(δ * (ωB (e ι)).dist z.1 y'.1)) ≤
      Real.exp (16 * κ) * Real.exp (-(δ / 2 * sh.fine.dF z.1 y'.1)) := by
    rw [show w = _ from ((h.walk ι).walkParam_eq m n Yc s).symm]
    exact norm_walkParam_mul_exp_le hB hκ hδ hδM ((paramCubes_fine_succ sh m n Yc).symm ▸ hs)
      (ωB (e ι)) z.1 y'.1
  rw [ite_eq_left hy]
  set L := Finset.univ.filter fun y' : Bp sh.fine ↦
    y'.1 ∈ enl (ωB (e ι)).last.1 ((ωB (e ι)).last.2 + 5)
  calc ‖w‖ * κ₂.blk ΦA.U (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) y
      ≤ ‖w‖ * (ε * b ι * vectorBlockSpacing A y.1 ^ p *
          ∑ y' ∈ L, Real.exp (-(δ * (ωB (e ι)).dist z.1 y'.1)) * κ₁.blk ΦB.U f y') :=
        mul_le_mul_of_nonneg_left (h.bound ι (hX h0) f y z hz hy) (norm_nonneg _)
    _ = ε * b ι * vectorBlockSpacing A y.1 ^ p *
          ∑ y' ∈ L, ‖w‖ * Real.exp (-(δ * (ωB (e ι)).dist z.1 y'.1)) * κ₁.blk ΦB.U f y' := by
        simp only [mul_assoc, ← Finset.mul_sum]; ring
    _ ≤ ε * b ι * vectorBlockSpacing A y.1 ^ p * ∑ y' : Bp sh.fine,
          Real.exp (16 * κ) * Real.exp (-(δ / 2 * sh.fine.dF z.1 y'.1)) * κ₁.blk ΦB.U f y' := by
        gcongr
        refine (Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_right (hw y') (hf y')).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y' _ _ ↦ ?_)
        exact mul_nonneg (by positivity) (hf y')
    _ = _ := by simp only [mul_assoc, ← Finset.mul_sum]; ring

/-- **The block bound of the sum of the defects** (Supplement, the proof of
`lem:two-run-parameter-operators`; Core `lem:walk-expansion-parameters`(i) for one family): in the
torus setting, with `|s(Δ)| ≤ e^κ` and `δM ≥ 2¹⁴κ`, if the walks with `s_ω ≠ 0` lie in `Y`, the sum
`D = Σ_ι s_ι (Π K^B_ι - K^A_ι Π) f` satisfies
`[D]_y ≤ N'_𝒟 e^{16κ} B ε a_{j(y)}^p Σ_{y'} e^{-δd(y, y')/2} [f]_{y'}`.  The sum is over the points
of run B, and `z` is the point `y` in run B. -/
theorem blk_le_of_hasSum (hκ₂ : κ₂.IsContinuousBlockSeminorm) (hε : 0 ≤ ε) (hδ : 0 < δ) {m n : ℕ}
    (hA : A.IsFull n) (hB : ParamSetting sh.fine RW' m (n + 1)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hδM : 2 ^ 14 * κ ≤ δ * (A.L : ℝ) ^ m) {Yc : Set (Tor (ellT A.L A.mT))}
    {s : Tor (ellT A.L A.mT) → ℂ}
    (hs : ∀ c ∈ paramCubes (S := A) m n Yc, ‖s c‖ ≤ Real.exp κ)
    (hX : ∀ ι, walkParam (S := A) m n Yc s (ωA ι) ≠ 0 → (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y) {f : F₁}
    {D : E₂} (hf : ∀ y, 0 ≤ κ₁.blk ΦB.U f y)
    (hD : HasSum (fun ι ↦ walkParam (S := A) m n Yc s (ωA ι) •
      (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f))) D)
    (y : Bp A) (z : Bp sh.fine) (hz : sh.fine.ef z.1 = A.ef y.1) :
    κ₂.blk ΦA.U D y ≤ defectCount RW * Real.exp (16 * κ) * B * ε * vectorBlockSpacing A y.1 ^ p *
      ∑ y' : Bp sh.fine, Real.exp (-(δ / 2 * sh.fine.dF z.1 y'.1)) * κ₁.blk ΦB.U f y' := by
  classical
  let c (ι : IA) : ℝ := if y.1 ∈ enl (ωA ι).first.1 ((ωA ι).first.2 + 5) then b ι else 0
  set R := Real.exp (16 * κ) * ε * vectorBlockSpacing A y.1 ^ p *
    ∑ y' : Bp sh.fine, Real.exp (-(δ / 2 * sh.fine.dF z.1 y'.1)) * κ₁.blk ΦB.U f y'
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by positivity)
    (zpow_pos (vectorBlockSpacing_pos A y.1) p).le)
    (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (hf y'))
  have hc₀ (ι : IA) : 0 ≤ c ι := by
    simp only [c]; split_ifs; exacts [h.nonneg ι, le_rfl]
  have hc (T : Finset IA) : ∑ ι ∈ T, c ι ≤ defectCount RW * B := by
    rw [← Finset.sum_filter]
    exact h.sum_bound_le hA y.1 _ fun ι hι ↦ (Finset.mem_filter.1 hι).2
  have hcs : Summable c := summable_of_sum_le hc₀ hc
  have hle := fun ι ↦ h.blk_smul_defect_le hκ₂.toIsBlockNorm hε hδ hB hκ hδM hs ι (hX ι) hf y z hz
  have hblk := Summable.of_nonneg_of_le (fun ι ↦ hκ₂.nonneg ΦA.U _ y) hle (hcs.mul_right R)
  rw [← hD.tsum_eq]
  calc _ ≤ _ := hκ₂.blk_tsum_le ΦA.U y hblk
    _ ≤ ∑' ι, c ι * R := hblk.tsum_le_tsum hle (hcs.mul_right R)
    _ = (∑' ι, c ι) * R := tsum_mul_right
    _ ≤ defectCount RW * B * R := mul_le_mul_of_nonneg_right (hcs.tsum_le_of_sum_le hc) hR
    _ = _ := by simp only [R]; ring

end HasDefectBounds

end WilsonLoop
end CoreLean
