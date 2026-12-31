module

public import CoreLean.WilsonLoop.Core.AffineTermsSeen
public import CoreLean.WilsonLoop.Core.ConstantShift
public import CoreLean.WilsonLoop.Core.FirstFormBound
public import CoreLean.WilsonLoop.Core.FluctuationFieldBound

/-!
# The operator `𝒞` on the second form

The form `Δ^{(2)}` of a pair is formed with the second derivatives `C^{(2)}` of the averages and with the transposed
current `H_π^T J`. Core, `lem:collar-response`, bounds `𝒞Δ^{(2)}_π A` with the current in the form `J = D^*K + p`.
Here the bound is proved with two weights: the first contains the norms of `K` and `p`, the second the field norm of
`A`, and the result is bounded in the product of the two.

## Main statements

* `CoreLean.WilsonLoop.C2_apply_of_scale_eq_zero`: the averages of layer zero are linear.
* `CoreLean.WilsonLoop.HasBaseOperators.dirichletDelta2_congr`: `Δ^{(2)}` depends on the current at the bonds with an
  end in `Ω_1` only.
* `CoreLean.WilsonLoop.HasBaseOperators.transposeCurrent_le`: the transposed current in a weight.
* `CoreLean.WilsonLoop.HasBaseOperators.landauValueNorm_dirichletDelta2_le`: the form `Δ^{(2)}` with two weights.
* `CoreLean.WilsonLoop.HasBaseOperators.remainder_secondForm_le`: the operator `𝒞` on `Δ^{(2)}_π`.

## References

* Core, `lem:collar-response`, "The form `Δ^{(2)}_π`"; `def:landau-operators`(iii), (iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages WalkLocal SFBounds SequenceOperators BlockFormDirichlet PairConcrete
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {L : ℕ} {C : BaseConstants N L}
  {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
  {X J : Form1 N (SequenceAverages.N0 S)} {α₁ β γ : ℝ}

local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

omit [NeZero N] in
/-- **The averages of layer zero are linear**: their second derivatives vanish. -/
theorem C2_apply_of_scale_eq_zero (V : Config N (SequenceAverages.N0 S)) (A B : Form1 N (SequenceAverages.N0 S))
    {c : LBond S} (hc : c.scale = 0) : C2 S (fun _ ↦ True) logM V A B c = 0 := by
  obtain ⟨⟨j, y, μ⟩, hq⟩ := c
  change j = 0 at hc
  subst hc
  obtain ⟨l, hl⟩ : ∃ l : Form1 N (SequenceAverages.N0 S) →L[ℂ] Matrix (Fin N) (Fin N) ℂ,
      ∀ F, remMap S (fun _ ↦ True) logM V ⟨(0, y, μ), hq⟩ F = l F :=
    ⟨(aC S) • ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Site (SequenceAverages.N0 S) ↦ Matrix (Fin N) (Fin N) ℂ) (crd S 0 y)).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) μ)), fun _ ↦ rfl⟩
  have h₁ : remMap S (fun _ ↦ True) logM V ⟨(0, y, μ), hq⟩ = l := funext hl
  have h₂ : fderiv ℂ (l : Form1 N (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) = fun _ ↦ l :=
    funext fun x ↦ l.fderiv
  obtain ⟨t, h₃⟩ : ∃ t : ℂ, C2 S (fun _ ↦ True) logM V A B ⟨(0, y, μ), hq⟩ =
      t • fderiv ℂ (fderiv ℂ (remMap S (fun _ ↦ True) logM V ⟨(0, y, μ), hq⟩)) 0 A B := ⟨_, rfl⟩
  rw [h₃, h₁, h₂, fderiv_fun_const]
  simp

/-- The corrected propagator depends on the current at the bonds with an end in `Ω_1` only. -/
theorem dirichletGpi_congr (h : HasResponseOperators hG ΩD V J) {J₁ J₂ : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ μ x, (μ, x) ∈ RetainedVariational.supportInteriorBonds S → J₁ μ x = J₂ μ x) :
    dirichletGpi S hG (⟨fun _ ↦ True, logM, V, J₁, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) =
      dirichletGpi S hG (⟨fun _ ↦ True, logM, V, J₂, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) := by
  unfold dirichletGpi
  rw [dirichletDeltaPi_congr h hJ]

/-- The inverses which belong to the corrected propagator at the pair. -/
theorem HasBaseOperators.isUnit_correctedGreen (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) :
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (DeltaAD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
      dirichletDeltaPi S hG (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N))) ∧
    RetainedPairBlockInverse hG ΩD V
      (dirichletGpi S hG (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N)) C.θ C.Bd := by
  have hp := h.pair
  subst hV
  exact ⟨hp.1.2.1, hp.2.1.2.1⟩

/-- **The averages of the first lift**: `QH_πμ = πμ` on the retained rows. -/
theorem HasBaseOperators.dirichletHpi_averages (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) (μ : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (c : retainedLayerBonds S ΩD) :
    Qseq S (fun _ ↦ True) logM V (dirichletHpi hG ΩD V J μ) c.val = piProj hG (μ c.val) := by
  have hresp := h.response
  obtain ⟨hu, hb⟩ := h.isUnit_correctedGreen hV
  rw [← hV] at hresp
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ (Form1 N (SequenceAverages.N0 S)),
    T = DeltaAD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
      dirichletDeltaPi S hG (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) := ⟨_, rfl⟩
  have hF : dirichletGpi S hG (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) =
    cinv (piF1 hG (S.ef ⁻¹' ΩD)) T := by rw [hT]; rfl
  have hunit := hb.unit
  rw [← hT] at hu
  rw [hF] at hunit
  have h₁ : dirichletHpi hG ΩD V J μ = retainedNestedConstrainedResponse hG ΩD V T μ 0 := by
    have h₂ : dirichletHpi hG ΩD V J μ = cinv (piF1 hG (S.ef ⁻¹' ΩD)) T (QseqStar S (fun _ ↦ True) logM V
      (retainedLayerInverseL hG ΩD V (cinv (piF1 hG (S.ef ⁻¹' ΩD)) T) μ)) := by rw [← hF]; rfl
    rw [h₂]
    simp only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add]
  rw [h₁]
  exact (retained_nested_response_equations hG ΩD V T μ 0 hu hunit hresp.average).2.1 c

/-- **The first lift of data which vanish on layer zero vanishes on the bonds without an end in `Ω_1`.** -/
theorem HasBaseOperators.dirichletHpi_apply_eq_zero (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) {μ : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (hμ : ∀ c, c.scale = 0 → μ c = 0) {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : (i, x) ∉ RetainedVariational.supportInteriorBonds S) : dirichletHpi hG ΩD V J μ i x = 0 := by
  by_cases hd : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
  · have hb : RetainedVariational.supportZeroBond S i x hx ∈ retainedLayerBonds S ΩD := by
      change S.ef x ∈ ΩD ∧ S.bend 0 (S.ef x) i ∈ ΩD
      rw [← ef_add_unit]
      exact hd
    have h₁ := h.dirichletHpi_averages hV μ ⟨_, hb⟩
    rw [RetainedVariational.support_Qseq_exterior, hμ _ rfl, RelativeAverage.piProj_self hG (G.lieCSubmodule hG).zero_mem] at h₁
    exact h₁
  · have hp : piF1 hG (S.ef ⁻¹' ΩD) (dirichletHpi hG ΩD V J μ) = dirichletHpi hG ΩD V J μ :=
      P_cinv (piF1_idem hG _) _
    exact RetainedVariational.eq_zero_of_piF1_eq_of_not_bondOf hp hd

/-- **The form `Δ^{(2)}` depends on the current at the bonds with an end in `Ω_1` only.** -/
theorem HasBaseOperators.dirichletDelta2_congr (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) {J' : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ μ x, (μ, x) ∈ RetainedVariational.supportInteriorBonds S → J μ x = J' μ x) :
    dirichletDelta2 hG ΩD V J = dirichletDelta2 hG ΩD V J' := by
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hreg := hc.quadraticProbe.regularity
  have hresp := h.response
  rw [← hV] at hreg hresp
  have hH : dirichletHpi hG ΩD V J' = dirichletHpi hG ΩD V J := by
    unfold dirichletHpi
    rw [dirichletGpi_congr hresp hJ]
  refine LinearMap.ext fun B ↦ sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos S)).1 _ fun A ↦ ?_)
  rw [pairForm1_symm, map_sub, dirichletDelta2_minimiser_pair hG ΩD V J hreg,
    dirichletDelta2_minimiser_pair hG ΩD V J' hreg, hH, ← mul_sub, ← map_sub, pairForm1_apply']
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ wpair_eq_zero_of_disjoint fun x hx ↦ ?_)
  have hb : (i, x) ∈ RetainedVariational.supportInteriorBonds S := by
    by_contra hb
    exact hx (h.dirichletHpi_apply_eq_zero hV (fun c hc ↦ C2_apply_of_scale_eq_zero V A B hc) hb)
  exact sub_eq_zero.2 (hJ i x hb)

/-- **The sum over the sites, in the units of the blocks**: `Σ_x (a₀/b(x))⁴ e^{-½ρ d(y, x)} ≤ c₁(½, ρ)`. -/
theorem sum_pow_four_mul_exp_le {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : S.toContSeq.r1 (1 / 2) ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ x : Site (SequenceAverages.N0 S), (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 4 *
      Real.exp (-(1 / 2 * ρ * dB S y ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩)) ≤
      S.toContSeq.c1 (1 / 2) ρ := by
  have ha₀ := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  rw [SmallFieldBlocks.sum_blocks S.toDomSeq]
  refine le_trans (Finset.sum_le_sum fun y' hy' ↦ ?_)
    (S.summation_fine (α := 1 / 2) (δ := ρ) (by norm_num) hρ hsep y.2)
  obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.1 hy'
  have hterm : ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y') y',
      (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 4 *
        Real.exp (-(1 / 2 * ρ * dB S y ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩)) =
      (((S.L : ℝ) ^ S.toDomSeq.sc y') ^ 4)⁻¹ * Real.exp (-(1 / 2 * ρ * S.dF y.1 y')) := fun x hx ↦ by
    have h₁ : SmallFieldBlocks.bc S.toDomSeq x = y' := by
      have h₂ := (Finset.mem_filter.1 hx).2
      rw [← hx₀] at h₂ ⊢
      exact (SmallFieldBlocks.fiber_eq S.toDomSeq x₀ x).2 h₂
    have h₂ : S.toDomSeq.sc x = S.toDomSeq.sc y' := by
      rw [← h₁]; exact (SmallFieldBlocks.sc_bc S.toDomSeq x).symm
    have h₃ : dB S y ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ = S.dF y.1 y' := by
      rw [← h₁]; rfl
    rw [h₃]
    congr 1
    unfold vectorBlockSpacing
    rw [h₂]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, SFBounds.card_Blk S hy', ← mul_assoc]
  refine le_of_eq ?_
  have h₁ : (S.L : ℝ) ^ (4 * S.toDomSeq.sc y') * (((S.L : ℝ) ^ S.toDomSeq.sc y') ^ 4)⁻¹ = 1 := by
    rw [mul_comm 4, pow_mul]; exact mul_inv_cancel₀ (by positivity)
  rw [h₁, one_mul]

/-- **The pairing of two functions** whose product is of the order `-4` and decays from `y`. -/
theorem norm_pair0_le {ρ P : ℝ} (hρ : 0 < ρ) (hP : 0 ≤ P)
    (hsep : S.toContSeq.r1 (1 / 2) ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S)
    {l l' : Form0 N (SequenceAverages.N0 S)}
    (h : ∀ x, vectorBlockSpacing S x ^ 4 * (‖l x‖ * ‖l' x‖) ≤ P * Real.exp (-(1 / 2 * ρ * dB S y
      ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩))) :
    ‖pair0 (aC S) l l'‖ ≤ S.toContSeq.c1 (1 / 2) ρ * P := by
  have ha₀ := SequenceAverages.a0_pos S
  unfold pair0
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ x : Site (SequenceAverages.N0 S), ‖aC S ^ 4 * ntr (l x * l' x)‖ ≤
      P * ((SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 4 * Real.exp (-(1 / 2 * ρ * dB S y
        ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩))) := fun x ↦ by
    have hb := vectorBlockSpacing_pos S x
    have h₁ : ‖ntr (l x * l' x)‖ ≤ ‖l x‖ * ‖l' x‖ :=
      (norm_ntr_mul_le _ _).trans
        (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _) (hs_nonneg _) (norm_nonneg _))
    have h₂ : ‖aC S ^ 4‖ = SequenceAverages.a0 S ^ 4 := by
      rw [norm_pow]
      change ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ ^ 4 = _
      rw [Complex.norm_real, Real.norm_of_nonneg ha₀.le]
    rw [norm_mul, h₂]
    calc SequenceAverages.a0 S ^ 4 * ‖ntr (l x * l' x)‖
        ≤ SequenceAverages.a0 S ^ 4 * (‖l x‖ * ‖l' x‖) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 4 *
            (vectorBlockSpacing S x ^ 4 * (‖l x‖ * ‖l' x‖)) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left (h x) (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_pow_four_mul_exp_le hρ hsep y) hP

/-- **The test of a matrix by the normalised trace.** -/
theorem mul_norm_le_of_forall_ntr_le (Y : Matrix (Fin N) (Fin N) ℂ) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (h : ∀ Z : Matrix (Fin N) (Fin N) ℂ, t * ‖ntr (Z * Y)‖ ≤ T * ‖Z‖) : t * ‖Y‖ ≤ N * T := by
  have h₁ := h Y.conjTranspose
  rw [Schur.ntr_conj_self, Matrix.l2_opNorm_conjTranspose, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h₁
  have h₂ := opNorm_le_sqrt_mul_hs Y
  have hN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  by_cases h₀ : hs Y = 0
  · rw [h₀, mul_zero] at h₂
    rw [le_antisymm h₂ (norm_nonneg _), mul_zero]; positivity
  have hpos : 0 < hs Y := lt_of_le_of_ne (hs_nonneg _) (Ne.symm h₀)
  have h₃ : t * hs Y ≤ T * √N := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc t * hs Y * hs Y = t * hs Y ^ 2 := by ring
      _ ≤ T * ‖Y‖ := h₁
      _ ≤ T * (√N * hs Y) := mul_le_mul_of_nonneg_left h₂ hT
      _ = _ := by ring
  calc t * ‖Y‖ ≤ t * (√N * hs Y) := mul_le_mul_of_nonneg_left h₂ ht
    _ = √N * (t * hs Y) := by ring
    _ ≤ √N * (T * √N) := mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _)
    _ = (√N * √N) * T := by ring
    _ = N * T := by rw [hN]

open scoped Classical in
omit [NeZero N] in
/-- The pairing of the layer data of one bond. -/
private theorem pairLB_single (c : retainedLayerBonds S ΩD) (Z : Matrix (Fin N) (Fin N) ℂ)
    (ν : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    pairLB S N (extendLayerData S (Pi.single c Z)) ν = ((c.val.ac ^ 4 : ℝ) : ℂ) * ntr (Z * ν c.val) := by
  rw [extendLayerData_pair, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp [ntr]

/-- **The transposed current in a weight**: for `J = D^*K + p` on the bonds with an end in `Ω_1`, the transposed
current `H_π^T(D^*K + p)` vanishes off the retained rows, and its norm of the order `-3` in a weight of a rate
`r ≤ θ/4` is at most a multiple of the values of `K` and `p` in this weight. The pairing with the kernel of `H_π`
takes the divergence of `K` onto the kernel, so that no difference of `K` enters. -/
theorem HasBaseOperators.transposeCurrent_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) {r : ℝ} (hr : r ≤ C.θ / 4)
    {w : Bp S → ℝ} (hw : landauWeightOfRate r w) {J' : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hJ' : J' = landauDivergenceCurrent V K 0 p) (hanti : ∀ μ ν z, K ν μ z = -K μ ν z)
    (hJ : ∀ μ x, (μ, x) ∈ RetainedVariational.supportInteriorBonds S → J μ x = J' μ x) {m : ℝ} (hm : 0 ≤ m)
    (hK : landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) ≤ m) (hp : landauValueNorm w (-3) p ≤ m) :
    (∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD V J' c = 0) ∧
    ∀ c, retainedAverageLayerWeight S w (-3) c * ‖dirichletHpiTransposeCurrent hG ΩD V J' c‖ ≤
      N * (36 * S.toContSeq.c1 (1 / 2) (C.θ / 2) * C.Bd * m) := by
  classical
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hθ := C.θ_pos
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hsep := hc.separationLayer
  have hresp := h.response
  obtain ⟨hu, hb⟩ := h.isUnit_correctedGreen hV
  obtain ⟨K₀, ψ₀, p₀, hJ₀, hdiv⟩ := h.exists_divergence
  have hlift := hdiv.2.2.1
  rw [← hV] at hresp hJ₀
  dsimp only at hlift
  rw [← hV, ← hJ₀] at hlift
  have hF := dirichletGpi_congr hresp hJ
  have hinv := hresp.invertible
  have hH : dirichletHpi hG ΩD V J' = dirichletHpi hG ΩD V J := by unfold dirichletHpi; rw [hF]
  have hzero : ∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD V J' c = 0 :=
    dirichletHpiTransposeCurrent_zero hG ΩD V J' hinv.1 hinv.2.1 (by rw [← dirichletDeltaPi_congr hresp hJ]; exact hu)
      (by rw [← hF]; exact hb.unit)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = S.toContSeq.c1 (1 / 2) (C.θ / 2) := ⟨_, rfl⟩
  have hc₁₀ : 0 ≤ c₁ := by rw [hc₁]; unfold Summation.ContSeq.c1; positivity
  rw [← hc₁]
  refine ⟨hzero, fun c ↦ ?_⟩
  by_cases hcr : c ∈ retainedLayerBonds S ΩD
  swap
  · rw [hzero c hcr, norm_zero, mul_zero]; positivity
  obtain ⟨y, hy⟩ : ∃ y : Bp S, y = layerInitialCenter c := ⟨_, rfl⟩
  have hac := c.ac_pos
  -- the test by one bond
  have htest : ∀ Z : Matrix (Fin N) (Fin N) ℂ, w y * (c.ac ^ 4 * ‖ntr (Z * dirichletHpiTransposeCurrent hG ΩD V J' c)‖) ≤
      36 * c₁ * C.Bd * m * (c.ac * ‖Z‖) := fun Z ↦ by
    obtain ⟨u, hu'⟩ : ∃ u : Form1 N (SequenceAverages.N0 S),
      u = dirichletHpi hG ΩD V J (extendLayerData S (Pi.single ⟨c, hcr⟩ Z)) := ⟨_, rfl⟩
    have h₁ : ((c.ac ^ 4 : ℝ) : ℂ) * ntr (Z * dirichletHpiTransposeCurrent hG ΩD V J' c) = pairForm1 (aC S) u J' := by
      rw [← pairLB_single (S := S) (ΩD := ΩD) ⟨c, hcr⟩ Z, hu', ← hH, pairLB_symm S N, pairForm1_symm]
      exact transpose_spec (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
        (dirichletHpi hG ΩD V J') J' (extendLayerData S (Pi.single ⟨c, hcr⟩ Z))
    -- the kernel of the lift, in a weight which grows away from the bond
    obtain ⟨W, hW⟩ : ∃ W : Bp S → ℝ, ∀ z, W z = Real.exp (C.θ / 2 * dB S z y) := ⟨_, fun _ ↦ rfl⟩
    have hWr : landauWeightOfRate (C.θ / 2) W := by
      refine ⟨fun z ↦ by rw [hW]; exact Real.exp_pos _, fun z z' ↦ ?_⟩
      rw [hW, hW, ← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (S.dF_triangle z.1 z'.1 y.1) (by positivity))
    have hself : W y = 1 := by
      have h₂ : dB S y y = 0 := S.dF_self y.1
      rw [hW, h₂, mul_zero, Real.exp_zero]
    have hfield : landauFieldNorm V W u ≤ C.Bd * (c.ac * ‖Z‖) := by
      have h₂ := hlift (dirichletHpi hG ΩD V J) (by simp) W (C.θ / 2) (by positivity) le_rfl hWr
        (Pi.single ⟨c, hcr⟩ Z) (c.ac * ‖Z‖) (by positivity) fun c' ↦ by
          by_cases hcc : c' = ⟨c, hcr⟩
          · subst hcc
            unfold retainedAverageLayerWeight
            rw [Pi.single_eq_same, ← hy, hself, neg_neg, Real.rpow_one, one_mul]
          · rw [Pi.single_eq_of_ne hcc, norm_zero, mul_zero]; positivity
      rw [← hu'] at h₂
      have h₃ : 0 ≤ retainedDivergenceOperatorGradientNorm V W β u :=
        landauLocalHolderNorm_nonneg V (fun v ↦ (hWr.1 v).le) β (-2)
          (fun i : Fin 4 × Fin 4 ↦ Dfw (aC S) V i.1 (u i.2))
      linarith only [h₂, h₃]
    -- the products decay from the bond
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (w y)⁻¹ * (C.Bd * (c.ac * ‖Z‖) * m) := ⟨_, rfl⟩
    have hwy : 0 < w y := hw.1 y
    have hP₀ : 0 ≤ P := by rw [hP]; positivity
    have hprod : ∀ (x : Site (SequenceAverages.N0 S)) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        landauSiteWeight W x * A ≤ C.Bd * (c.ac * ‖Z‖) → landauSiteWeight w x * B ≤ m →
        A * B ≤ P * Real.exp (-(1 / 2 * (C.θ / 2) * dB S y
          ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩)) := fun x A B hA₀ hB₀ hA hB ↦ by
      obtain ⟨z, hz⟩ : ∃ z : Bp S, z = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ := ⟨_, rfl⟩
      change W ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ * A ≤ _ at hA
      change w ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ * B ≤ m at hB
      rw [← hz] at hA hB ⊢
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d = dB S y z := ⟨_, rfl⟩
      have hd₀ : 0 ≤ d := by rw [hd]; exact dB_nonneg S y z
      have hdz : dB S z y = d := by rw [hd]; exact S.dF_comm z.1 y.1
      have h₃ := hw.2 y z
      rw [← hd] at h₃ ⊢
      have h₄ : w y ≤ Real.exp (C.θ / 4 * d) * w z :=
        h₃.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr hd₀)) (hw.1 z).le)
      rw [hW, hdz] at hA
      have h₅ : w y * B ≤ Real.exp (C.θ / 4 * d) * m := by
        refine (mul_le_mul_of_nonneg_right h₄ hB₀).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
      have h₆ : Real.exp (C.θ / 2 * d) = Real.exp (C.θ / 4 * d) * Real.exp (1 / 2 * (C.θ / 2) * d) := by
        rw [← Real.exp_add]; congr 1; ring
      have h₇ := mul_le_mul hA h₅ (by positivity) (by positivity)
      rw [h₆] at h₇
      have hE := Real.exp_pos (C.θ / 4 * d)
      have h₈ : Real.exp (1 / 2 * (C.θ / 2) * d) * (w y * (A * B)) ≤ C.Bd * (c.ac * ‖Z‖) * m := by
        refine le_of_mul_le_mul_left ?_ hE
        linarith only [h₇]
      rw [hP, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ hwy]
      linarith only [h₈]
    have hρ : 0 < C.θ / 2 := by positivity
    have hdiff : ∀ i j : Fin 4, ‖pair0 (aC S) (D1 (aC S) V u i j) (K i j)‖ ≤ c₁ * (2 * P) := fun i j ↦ by
      rw [hc₁]
      refine norm_pair0_le hρ (by positivity) hsep y fun x ↦ ?_
      have hbx := vectorBlockSpacing_pos S x
      have hWx : 0 ≤ landauSiteWeight W x := (hWr.1 _).le
      have g₁ := (landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V W u i j x).trans hfield
      have g₂ := (landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm V W u j i x).trans hfield
      have g₃ : ‖D1 (aC S) V u i j x‖ ≤ ‖Dfw (aC S) V i (u j) x‖ + ‖Dfw (aC S) V j (u i) x‖ := norm_sub_le _ _
      have g₄ := (landauValue_sample_le w (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (i, j) x).trans hK
      rw [neg_neg, Real.rpow_ofNat] at g₄
      have g₅ := mul_le_mul_of_nonneg_left g₃ (mul_nonneg hWx (sq_nonneg (vectorBlockSpacing S x)))
      have g₆ := hprod x (vectorBlockSpacing S x ^ 2 * ‖D1 (aC S) V u i j x‖ / 2)
        (vectorBlockSpacing S x ^ 2 * ‖K i j x‖) (by positivity) (by positivity)
        (by linarith only [g₁, g₂, g₅]) (by linarith only [g₄])
      linarith only [g₆]
    have hval : ∀ i : Fin 4, ‖pair0 (aC S) (u i) (p i)‖ ≤ c₁ * P := fun i ↦ by
      rw [hc₁]
      refine norm_pair0_le hρ hP₀ hsep y fun x ↦ ?_
      have hbx := vectorBlockSpacing_pos S x
      have g₁ := (landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm V W u i x).trans hfield
      have g₂ := (landauValue_sample_le w (-3) p i x).trans hp
      rw [neg_neg, Real.rpow_ofNat] at g₂
      have g₃ := hprod x (vectorBlockSpacing S x * ‖u i x‖) (vectorBlockSpacing S x ^ 3 * ‖p i x‖) (by positivity)
        (by positivity) (by linarith only [g₁]) (by linarith only [g₂])
      linarith only [g₃]
    -- the two parts of the current
    have hJs : J' = Ds2 (aC S) V K + p := by
      have h₂ : D0 (aC S) V (0 : Form0 N (SequenceAverages.N0 S)) = 0 := by
        funext i x; simp [D0, Dfw, Ad]
      rw [hJ']
      unfold landauDivergenceCurrent
      rw [h₂, add_zero]
    have hpair : ‖pairForm1 (aC S) u J'‖ ≤ 36 * c₁ * P := by
      have hcP : 0 ≤ c₁ * P := mul_nonneg hc₁₀ hP₀
      rw [hJs, map_add, pairForm1_apply, pairForm1_apply,
        ← pair2_D1 (aC S) V u K fun i j _ ↦ funext fun x ↦ hanti i j x]
      have g₁ : ‖pair2 (aC S) (D1 (aC S) V u) K‖ ≤ 16 * (c₁ * (2 * P)) := by
        unfold pair2
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum (g := fun _ ↦ c₁ * (2 * P)) fun j _ ↦ ?_)).trans_eq ?_)
        · split_ifs
          · exact hdiff i j
          · rw [norm_zero]; positivity
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have g₂ : ‖pair1 (aC S) u p‖ ≤ 4 * (c₁ * P) := by
        unfold pair1
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hval i).trans_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      refine (norm_add_le _ _).trans ?_
      linarith only [g₁, g₂]
    rw [← h₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hac.le 4)] at hpair
    refine (mul_le_mul_of_nonneg_left hpair hwy.le).trans_eq ?_
    rw [hP]; field_simp
  have hfin := mul_norm_le_of_forall_ntr_le (dirichletHpiTransposeCurrent hG ΩD V J' c)
    (t := w y * c.ac ^ 3) (T := 36 * c₁ * C.Bd * m) (mul_nonneg (hw.1 y).le (by positivity)) (by positivity)
    fun Z ↦ by
      refine le_of_mul_le_mul_left ?_ hac
      linarith only [htest Z]
  unfold retainedAverageLayerWeight
  rw [neg_neg, Real.rpow_ofNat, ← hy]
  exact hfin

/-- **The form `Δ^{(2)}` with two weights**: the transposed current is measured in the first, the form in the second,
and the result in the product. -/
theorem HasBaseOperators.landauValueNorm_dirichletDelta2_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) (hRM : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {w₁ w₂ : Bp S → ℝ} (hw₂ : landauWeightOfRate (C.P.rate / 8) w₂)
    (hw : landauWeightOfRate (C.P.rate / 8) (fun y ↦ w₁ y * w₂ y)) {J' : Form1 N (SequenceAverages.N0 S)}
    {k : ℝ} (hk : 0 ≤ k) (hzero : ∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD V J' c = 0)
    (hcur : ∀ c, retainedAverageLayerWeight S w₁ (-3) c * ‖dirichletHpiTransposeCurrent hG ΩD V J' c‖ ≤ k)
    (A : Form1 N (SequenceAverages.N0 S)) :
    landauValueNorm (fun y ↦ w₁ y * w₂ y) (-3) (dirichletDelta2 hG ΩD V J' A) ≤
      32 * N * C.CQ * (retainedAverageWeightLoss S C.P.rate ^ 2 * k * landauValueNorm w₂ (-1) A) := by
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hprobe := hc.quadraticProbe
  rw [← hV] at hprobe
  have hrate := C.rate_pos.le
  have hCQ : 0 ≤ C.CQ := by linarith only [C.three_le_CQ]
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h₁ : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    linarith only [hRM, h₁]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = retainedAverageWeightLoss S C.P.rate := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; unfold retainedAverageWeightLoss; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = landauValueNorm w₂ (-1) A := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; exact landauValueNorm_nonneg w₂ (fun y ↦ (hw₂.1 y).le) (-1) A
  obtain ⟨μ, hμ⟩ : ∃ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, μ = dirichletHpiTransposeCurrent hG ΩD V J' :=
    ⟨_, rfl⟩
  have hpair := dirichletDelta2_pair hG ΩD V J' hprobe.regularity
  rw [← hμ] at hzero hcur hpair
  rw [← hE, ← hM]
  refine landauValueNorm_le _ _ _ fun i x ↦ ?_
  have hW : 0 ≤ retainedAverageFineWeight S (fun y ↦ w₁ y * w₂ y) (-3) x :=
    mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have hC₀ : 0 ≤ C.CQ * (E ^ 2 * k * M) := by positivity
  refine (layer_quadratic_bound_from_count S (C2 S (fun _ ↦ True) logM V) (dirichletDelta2 hG ΩD V J') μ hpair
    A i x (n := 16) (retainedAverage_support_card hRM₂ x i)
    (w := retainedAverageFineWeight S (fun y ↦ w₁ y * w₂ y) (-3) x) (C := C.CQ * (E ^ 2 * k * M)) hW hC₀
    fun Z c ↦ ?_).trans_eq (by push_cast; ring)
  by_cases hb : (x, i) ∈ layerAverageSupport S c
  · rw [ite_eq_left hb]
    have hac := c.ac_pos
    -- the form on the support of the average
    obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = w₂ (layerInitialCenter c) * c.ac := ⟨_, rfl⟩
    have hW₀ : 0 < W := by rw [hWdef]; exact mul_pos (hw₂.1 _) hac
    have hW₁ : retainedAverageLayerWeight S w₂ (-1) c = W := by
      unfold retainedAverageLayerWeight; rw [neg_neg, Real.rpow_one, hWdef]
    have hAb : ∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ E * M / W := fun b hb' ↦ by
      have h₁ := (retainedAverage_weight_comparison hrate hRM hw₂ (σ := -1) (by norm_num) c b hb').2
      rw [hW₁, ← hE] at h₁
      have h₂ : retainedAverageFineWeight S w₂ (-1) b.1 * ‖A b.2 b.1‖ ≤ M := by
        rw [hM]; exact landauValue_sample_le w₂ (-1) A b.2 b.1
      rw [le_div_iff₀' hW₀]
      refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ hE₀
    have hY := hprobe.bound A i x Z c (E * M / W) (by positivity) hAb
    rw [ite_eq_left hb] at hY
    obtain ⟨Y, hYdef⟩ : ∃ Y : Matrix (Fin N) (Fin N) ℂ, Y = C2 S (fun _ ↦ True) logM V (sgl S i x Z) A c :=
      ⟨_, rfl⟩
    rw [← hYdef] at hY ⊢
    have htr : ‖ntr (μ c * Y)‖ ≤ ‖μ c‖ * ‖Y‖ :=
      (norm_ntr_mul_le _ _).trans
        (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _) (hs_nonneg _) (norm_nonneg _))
    -- the weight of the source
    have h₃ : retainedAverageFineWeight S (fun y ↦ w₁ y * w₂ y) (-3) x * (c.ac * ‖μ c‖) ≤ E * W * k := by
      have h₁ := (retainedAverage_weight_comparison hrate hRM hw (σ := -3) (by norm_num) c (x, i) hb).1
      rw [← hE] at h₁
      have h₂ : retainedAverageLayerWeight S (fun y ↦ w₁ y * w₂ y) (-3) c * c.ac =
          W * retainedAverageLayerWeight S w₁ (-3) c := by
        unfold retainedAverageLayerWeight; rw [hWdef]; ring
      calc _ ≤ E * retainedAverageLayerWeight S (fun y ↦ w₁ y * w₂ y) (-3) c * (c.ac * ‖μ c‖) :=
            mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = E * (retainedAverageLayerWeight S (fun y ↦ w₁ y * w₂ y) (-3) c * c.ac) * ‖μ c‖ := by ring
        _ = E * W * (retainedAverageLayerWeight S w₁ (-3) c * ‖μ c‖) := by rw [h₂]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcur c) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hac.le _)]
    calc retainedAverageFineWeight S (fun y ↦ w₁ y * w₂ y) (-3) x * (c.ac ^ 4 * ‖ntr (μ c * Y)‖)
        ≤ retainedAverageFineWeight S (fun y ↦ w₁ y * w₂ y) (-3) x * (c.ac ^ 4 * (‖μ c‖ *
            (C.CQ * c.ac * (SequenceAverages.a0 S ^ 4 / c.ac ^ 4) * ‖Z‖ * (E * M / W)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htr.trans ?_) (by positivity)) hW
          exact mul_le_mul_of_nonneg_left hY (norm_nonneg _)
      _ = SequenceAverages.a0 S ^ 4 * C.CQ * ‖Z‖ * (E * M / W) *
            (retainedAverageFineWeight S (fun y ↦ w₁ y * w₂ y) (-3) x * (c.ac * ‖μ c‖)) := by
          field_simp
      _ ≤ SequenceAverages.a0 S ^ 4 * C.CQ * ‖Z‖ * (E * M / W) * (E * W * k) :=
          mul_le_mul_of_nonneg_left h₃ (by have := SequenceAverages.a0_pos S; positivity)
      _ = SequenceAverages.a0 S ^ 4 * (C.CQ * (E ^ 2 * k * M)) * ‖Z‖ := by field_simp
  · obtain ⟨n, hn⟩ : ∃ n : Site (SequenceAverages.N0 S) × Fin 4 → ℝ, ∀ b, n b = ‖A b.2 b.1‖ := ⟨_, fun _ ↦ rfl⟩
    have hn₀ : ∀ b, 0 ≤ n b := fun b ↦ by rw [hn]; exact norm_nonneg _
    have hAb : ∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ ∑ b' ∈ layerAverageSupport S c, n b' :=
      fun b hb' ↦ by
        rw [← hn b]
        exact Finset.single_le_sum (s := layerAverageSupport S c) (f := n) (a := b) (fun e _ ↦ hn₀ e) hb'
    have hrow := hprobe.bound A i x Z c (∑ b' ∈ layerAverageSupport S c, n b')
      (Finset.sum_nonneg fun b _ ↦ hn₀ b) hAb
    rw [ite_eq_right hb] at hrow ⊢
    rw [norm_le_zero_iff.1 hrow]
    simp [ntr]

/-- The remainder does not see the part of a source which is orthogonal to `𝔤^c`. -/
theorem HasBaseOperators.remainder_PcalT_piF1 (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) (f : Form1 N (SequenceAverages.N0 S)) :
    responseRemainder hG ΩD V J (dirichletPcalT hG
        (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) (piF1 hG Set.univ f)) =
      responseRemainder hG ΩD V J (dirichletPcalT hG
        (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) f) := by
  have hresp := h.response
  rw [← hV] at hresp
  have hinv := hresp.invertible
  have hsupp : ∀ B, piF1 hG (S.ef ⁻¹' ΩD) (responseRemainder hG ΩD V J B) = responseRemainder hG ΩD V J B :=
    fun B ↦ by
      rw [responseRemainder_eq_Gtop, Gtop, Hop]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, piF1_dirichletG1]
  have hfix : ∀ B, piF1 hG Set.univ (dirichletPcal hG
      (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) (responseRemainder hG ΩD V J B)) =
      dirichletPcal hG (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N)
        (responseRemainder hG ΩD V J B) := fun B ↦ by
    have hLie : ∀ i x, responseRemainder hG ΩD V J B i x ∈ G.lieC := fun i x ↦ by
      rw [← hsupp]; exact QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) _ i x
    funext i x
    have hm := dirichletPcal_mem_lieC hG
      (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) hresp.mem_complexified _ hLie i x
    simp [piF1, bondsOf, RelativeAverage.piProj_self hG hm]
  have hPT := dirichletPcalT_transpose hG
    (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) hinv.1 hinv.2.1
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos S)).1 _ fun B ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, responseRemainder_symm hresp, responseRemainder_symm hresp,
    hPT, hPT,
    CriticalSequence.piF1_symm hG Set.univ, hfix]

/-- **The bound of `𝒞Δ^{(2)}_π`** (Core, `lem:collar-response`, "The form `Δ^{(2)}_π`"), with two weights. -/
theorem HasBaseOperators.remainder_secondForm_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) (hRM : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hκ : κ₁ + κ₂ ≤ C.θ / 2) (hκ' : κ₁ ≤ C.θ / 4) {w₁ w₂ : Bp S → ℝ}
    (hw₁ : landauWeightOfRate κ₁ w₁) (hw₂ : landauWeightOfRate κ₂ w₂)
    {K : Form2 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hanti : ∀ μ ν z, K ν μ z = -K μ ν z)
    (hJ : ∀ μ x, (μ, x) ∈ RetainedVariational.supportInteriorBonds S → J μ x = landauDivergenceCurrent V K 0 p μ x)
    {m : ℝ} (hm : 0 ≤ m) (hK : landauValueNorm w₁ (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) ≤ m)
    (hp : landauValueNorm w₁ (-3) p ≤ m) {A : Form1 N (SequenceAverages.N0 S)} (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    retainedDivergenceOperatorResponseNorm V (fun y ↦ w₁ y * w₂ y) β
        (responseRemainder hG ΩD V J (dirichletDelta2pi hG ΩD V J A)) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate) *
        ((1 + 4 * (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
            retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) *
          retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β)) *
        (3 * √N * (32 * N * C.CQ * (retainedAverageWeightLoss S C.P.rate ^ 2 *
          (N * (36 * S.toContSeq.c1 (1 / 2) (C.θ / 2) * C.Bd * m)) *
            (C.CP * landauFieldNorm V w₂ A))))) := by
  have hrate := C.rate_pos
  have hθ := C.θ_le
  have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
  have hE : 0 ≤ retainedAverageWeightLoss S C.P.rate := by unfold retainedAverageWeightLoss; positivity
  have hCQ : 0 ≤ C.CQ := by linarith only [C.three_le_CQ]
  have hB₀ := C.coefficient_nonneg
  have hw := landauWeightOfRate_mul hw₁ hw₂
  have hw' : landauWeightOfRate (C.P.rate / 8) (fun y ↦ w₁ y * w₂ y) :=
    WalkFamilies.weight_rate_mono (by linarith only [hκ, hθ, hrate]) hw
  have hw₂' : landauWeightOfRate (C.P.rate / 8) w₂ :=
    WalkFamilies.weight_rate_mono (by linarith only [hκ, hκ₁, hθ, hrate]) hw₂
  obtain ⟨hBβ, -, -⟩ := h.sources hU hβ hβ₁ hw'
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hproj := hc.projectionValue J w₂ hw₂' A hA
  rw [← hV] at hproj
  obtain ⟨d, hd⟩ : ∃ d : PairConcrete.Data S N, d = ⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ := ⟨_, rfl⟩
  rw [← hd] at hproj
  obtain ⟨J', hJ'⟩ : ∃ J' : Form1 N (SequenceAverages.N0 S), J' = landauDivergenceCurrent V K 0 p := ⟨_, rfl⟩
  obtain ⟨hzero, hcur⟩ := h.transposeCurrent_le hV hκ' hw₁ hJ' hanti
    (by rw [hJ']; exact hJ) hm hK hp
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = N * (36 * S.toContSeq.c1 (1 / 2) (C.θ / 2) * C.Bd * m) := ⟨_, rfl⟩
  have hk₀ : 0 ≤ k := by rw [hk]; unfold Summation.ContSeq.c1; positivity
  rw [← hk] at hcur ⊢
  -- the source and its part with values in the Lie algebra
  obtain ⟨f, hf⟩ : ∃ f : Form1 N (SequenceAverages.N0 S), f = dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) :=
    ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : Form1 N (SequenceAverages.N0 S), f' = piF1 hG Set.univ f := ⟨_, rfl⟩
  have hf'v : ∀ i x, f' i x = piProj hG (f i x) := fun i x ↦ by rw [hf']; simp [piF1, bondsOf]
  have hf'L : ∀ i x, f' i x ∈ G.lieC := fun i x ↦ by rw [hf']; exact QLieC.piF1_mem hG Set.univ f i x
  have hfn : landauValueNorm (fun y ↦ w₁ y * w₂ y) (-3) f ≤ 32 * N * C.CQ *
      (retainedAverageWeightLoss S C.P.rate ^ 2 * k * (C.CP * landauFieldNorm V w₂ A)) := by
    rw [hf, h.dirichletDelta2_congr hV (J' := J') (by rw [hJ']; exact hJ)]
    refine (h.landauValueNorm_dirichletDelta2_le hV hRM hw₂' hw' hk₀ hzero hcur _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hproj (by positivity)) (by positivity)
  have hf'n : landauValueNorm (fun y ↦ w₁ y * w₂ y) (-3) f' ≤
      3 * √N * landauValueNorm (fun y ↦ w₁ y * w₂ y) (-3) f :=
    landauValueNorm_le _ _ _ fun i x ↦ by
      rw [hf'v]
      have h₁ := norm_piProj_le_sqrt hG (f i x)
      have h₂ := landauValue_sample_le (fun y ↦ w₁ y * w₂ y) (-3) f i x
      have h₃ : 0 ≤ landauSiteWeight (fun y ↦ w₁ y * w₂ y) x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) :=
        mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
      refine (mul_le_mul_of_nonneg_left h₁ h₃).trans ?_
      have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 3 * √(N : ℝ))
      linarith only [h₄]
  have hsplit : responseRemainder hG ΩD V J (dirichletDelta2pi hG ΩD V J A) =
      responseRemainder hG ΩD V J f' - responseRemainder hG ΩD V J (D0 (aC S) V
        (RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
          (Ds1 (aC S) V f')))) := by
    have h₁ : dirichletDelta2pi hG ΩD V J A = dirichletPcalT hG
        (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) f := by rw [hf, hd]; rfl
    rw [h₁, ← h.remainder_PcalT_piF1 hV f, ← hf', ← map_sub]
    rfl
  have h₁ := h.remainder_value_le (add_nonneg hκ₁ hκ₂) hκ hw f'
  have h₂ := h.remainder_gradient_le hU hβ hβ₁ (add_nonneg hκ₁ hκ₂) hκ hw hf'L
  rw [← hV] at h₁ h₂
  rw [hsplit]
  refine (retained_divergence_response_norm_sub_le V _ hw.1 β _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h.remainder_constant_nonneg
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 * (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
      retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) *
    retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) := ⟨_, rfl⟩
  have hZ₀ : 0 ≤ Z := by
    rw [hZ]
    unfold retainedGlobalSourceHolderConstant retainedGlobalBoundConstant retainedHolderNeighbourConstant
      Summation.ContSeq.c1
    positivity
  rw [← hZ]
  have h₃ := hf'n.trans (mul_le_mul_of_nonneg_left hfn (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1 + Z)
  linarith only [h₄]

end CoreLean.WilsonLoop
