module

public import CoreLean.WilsonLoop.Core.BaseSources
public import CoreLean.WilsonLoop.Core.DomSeqNearScales

/-!
# The source of the first gauge form with two weights

The form `Δ'_π` of a pair is of divergence form, with the two-form `i[K, λ]`, a function and a one-form, where
`J = D^*K + p` is the second entry and `λ` the gauge function (`RetainedDivergenceOperatorsAt`). The bounds of
the operators take `K` in the norm of the weight one. In the proof of Core, `lem:collar-response`, the two-form
`K` is bounded in the unit of a site and `λ` in the spacing, and both are seen from the site; the bounds below
have a weight for each factor.

## Main statements

* `CoreLean.WilsonLoop.landauLocalHolderNorm_commutator_le`: the local Hölder norm of `i[f, g]` in the product
  of two weights.
* `CoreLean.WilsonLoop.HasBaseOperators.vertex_local_le`: the function, the one-form and the form `m̃` of the
  vertex at a site `x`, with the bounds of `K` and `p` near `x` only.

## Implementation notes

The vertex at `x` contains `K` at the sites within the distance `2` of `x` and `p` at `x`. The existing bounds of
the vertex are therefore applied to `K` and `p` cut off to these sites. They use the values of `K` only, so that
the exponent of the Hölder norm in their hypotheses can be taken to be `0`, and the cut-off costs a constant.

## References

* Core, `lem:collar-response`, `eq:first-form-terms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages WalkLocal SFBounds SequenceOperators BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- **The local Hölder norm of a commutator** `i[f, g]` in the product of two weights, with the sum of the
orders. -/
theorem landauLocalHolderNorm_commutator_le {ι : Type} [Finite ι] [Nonempty ι]
    (V : Config N (SequenceAverages.N0 S)) {w₁ w₂ : Bp S → ℝ} (hw₁ : ∀ y, 0 < w₁ y) (hw₂ : ∀ y, 0 < w₂ y)
    {β : ℝ} (hβ : 0 ≤ β) (σ₁ σ₂ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    landauLocalHolderNorm V (fun y ↦ w₁ y * w₂ y) β (σ₁ + σ₂) (fun i x ↦ Complex.I • brk (f i x) (g x)) ≤
      4 * landauLocalHolderNorm V w₁ β σ₁ f * landauLocalHolderNorm V w₂ β σ₂ (fun _ : Unit ↦ g) := by
  choose A H hA hH htot hval hinc using fun y ↦ local_box_envelopes V w₁ hw₁ β σ₁ f y
  choose A' H' hA' hH' htot' hval' hinc' using
    fun y ↦ local_box_envelopes V w₂ hw₂ β σ₂ (fun _ : Unit ↦ g) y
  have hbrk : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ} {s t : ℝ}, ‖X‖ ≤ s → ‖Y‖ ≤ t → ‖brk X Y‖ ≤ 2 * s * t :=
    fun {X Y s t} hX hY ↦ brk_le_of hX hY
  refine retained_local_holder_norm_le V _ (fun y ↦ (mul_pos (hw₁ y) (hw₂ y)).le) β (σ₁ + σ₂) _
    (fun y ↦ 2 * A y * A' y) (fun y ↦ 2 * H y * (A' y + H' y) + 2 * A y * H' y) _
    (fun y ↦ by have := hA y; have := hA' y; positivity)
    (fun y ↦ by have := hA y; have := hA' y; have := hH y; have := hH' y; positivity)
    (fun y i x hx ↦ ?_) (fun y i x x' π hx hx' hne hd hπ ↦ ?_) fun y ↦ ?_
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact hbrk (hval y i x hx) (hval' y () x hx)
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ β := ⟨_, rfl⟩
    have ha : 0 < aB S y := aB_pos S y
    have hratio : (Blocks.d1 x x' : ℝ) / aB S y ≤ 1 := by
      rw [div_le_one ha]
      have h₁ : (Blocks.d1 x x' : ℝ) ≤ ((S.L ^ S.toDomSeq.sc y.1 : ℕ) : ℝ) := by exact_mod_cast hd
      exact h₁.trans_eq (by unfold aB; push_cast; rfl)
    have ht₀ : 0 ≤ t := by rw [ht]; positivity
    have ht₁ : t ≤ 1 := by rw [ht]; exact Real.rpow_le_one (by positivity) hratio hβ
    have h₁ := hinc y i x x' π hx hx' hne hd hπ
    have h₂ := hinc' y () x x' π hx hx' hne hd hπ
    rw [← ht] at h₁ h₂ ⊢
    have hAd : ‖Ad (V.hol π) (g x')‖ ≤ A' y + H' y := by
      have h₃ := norm_le_insert' (Ad (V.hol π) (g x')) (g x)
      have h₄ := mul_le_of_le_one_left (hH' y) ht₁
      linarith only [h₂, h₃, h₄, hval' y () x hx]
    have hsplit : Ad (V.hol π) (Complex.I • brk (f i x') (g x')) - Complex.I • brk (f i x) (g x) =
        Complex.I • (brk (Ad (V.hol π) (f i x') - f i x) (Ad (V.hol π) (g x')) +
          brk (f i x) (Ad (V.hol π) (g x') - g x)) := by
      rw [Ad_smul, Ad_brk, ← smul_sub, brk_sub_left, brk_sub_right]
      congr 1
      abel
    rw [hsplit, norm_smul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans ((add_le_add (hbrk h₁ hAd) (hbrk (hval y i x hx) h₂)).trans_eq ?_)
    ring
  · have ha : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
    have hs : (SequenceAverages.a0 S * aB S y) ^ (-(σ₁ + σ₂)) =
        (SequenceAverages.a0 S * aB S y) ^ (-σ₁) * (SequenceAverages.a0 S * aB S y) ^ (-σ₂) := by
      rw [← Real.rpow_add ha]; congr 1; ring
    have hone : ∀ σ : ℝ, (SequenceAverages.a0 S * aB S y) ^ (-σ) * (SequenceAverages.a0 S * aB S y) ^ σ = 1 :=
      fun σ ↦ by rw [← Real.rpow_add ha]; norm_num
    have hp₁ := (Real.rpow_pos_of_pos ha (-σ₁)).le
    have hp₂ := (Real.rpow_pos_of_pos ha (-σ₂)).le
    have h₁ : (SequenceAverages.a0 S * aB S y) ^ (-σ₁) * (w₁ y * (A y + H y)) ≤
        landauLocalHolderNorm V w₁ β σ₁ f := by
      refine (mul_le_mul_of_nonneg_left (htot y) hp₁).trans_eq ?_
      rw [← mul_assoc, hone, one_mul]
    have h₂ : (SequenceAverages.a0 S * aB S y) ^ (-σ₂) * (w₂ y * (A' y + H' y)) ≤
        landauLocalHolderNorm V w₂ β σ₂ (fun _ : Unit ↦ g) := by
      refine (mul_le_mul_of_nonneg_left (htot' y) hp₂).trans_eq ?_
      rw [← mul_assoc, hone, one_mul]
    have h₃ : 0 ≤ (SequenceAverages.a0 S * aB S y) ^ (-σ₁) * (w₁ y * (A y + H y)) :=
      mul_nonneg hp₁ (mul_nonneg (hw₁ y).le (add_nonneg (hA y) (hH y)))
    have h₄ : 0 ≤ (SequenceAverages.a0 S * aB S y) ^ (-σ₂) * (w₂ y * (A' y + H' y)) :=
      mul_nonneg hp₂ (mul_nonneg (hw₂ y).le (add_nonneg (hA' y) (hH' y)))
    have h₅ := mul_le_mul h₁ h₂ h₄ (h₃.trans h₁)
    have h₆ : 2 * A y * A' y + (2 * H y * (A' y + H' y) + 2 * A y * H' y) ≤
        4 * ((A y + H y) * (A' y + H' y)) := by
      have k₁ := mul_nonneg (hA y) (hA' y)
      have k₂ := mul_nonneg (hH y) (hA' y)
      have k₃ := mul_nonneg (hA y) (hH' y)
      have k₄ := mul_nonneg (hH y) (hH' y)
      linarith only [k₁, k₂, k₃, k₄]
    rw [hs]
    calc _ ≤ w₁ y * w₂ y * ((SequenceAverages.a0 S * aB S y) ^ (-σ₁) *
            (SequenceAverages.a0 S * aB S y) ^ (-σ₂)) * (4 * ((A y + H y) * (A' y + H' y))) :=
          mul_le_mul_of_nonneg_left h₆ (mul_nonneg (mul_pos (hw₁ y) (hw₂ y)).le (mul_nonneg hp₁ hp₂))
      _ = 4 * ((SequenceAverages.a0 S * aB S y) ^ (-σ₁) * (w₁ y * (A y + H y)) *
            ((SequenceAverages.a0 S * aB S y) ^ (-σ₂) * (w₂ y * (A' y + H' y)))) := by ring
      _ ≤ _ := by linarith only [h₅]

/-- **The local Hölder norm with the exponent `0`** of a function with `b(z)²‖f(z)‖ ≤ m` at every site. -/
theorem landauLocalHolderNorm_zero_le {ι : Type} [Finite ι] {V : Config N (SequenceAverages.N0 S)}
    (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    {m : ℝ} (hm : 0 ≤ m) {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ i z, vectorBlockSpacing S z ^ 2 * ‖f i z‖ ≤ m) :
    landauLocalHolderNorm V (fun _ ↦ 1) 0 (-2) f ≤ 4 * (S.L : ℝ) ^ 2 * m := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha : ∀ y : Bp S, 0 < SequenceAverages.a0 S * aB S y := fun y ↦
    mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hval : ∀ (y : Bp S) (i : ι) (z : Site (SequenceAverages.N0 S)),
      Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ‖f i z‖ ≤ (S.L : ℝ) ^ 2 * m / (SequenceAverages.a0 S * aB S y) ^ 2 := fun y i z hz ↦ by
    have hsc : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc z + 1 :=
      Blocks.DomSeq.sc_le_succ_of_dinf_le_pow (S := S.toDomSeq) hRM (x := z) (y := y.1) hz.le
    have hb : SequenceAverages.a0 S * aB S y ≤ (S.L : ℝ) * vectorBlockSpacing S z := by
      have h₁ : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ (S.toDomSeq.sc z + 1) := pow_le_pow_right₀ hL₁ hsc
      calc SequenceAverages.a0 S * aB S y = SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := rfl
        _ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ (S.toDomSeq.sc z + 1) :=
          mul_le_mul_of_nonneg_left h₁ (SequenceAverages.a0_pos S).le
        _ = (S.L : ℝ) * (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc z) := by rw [pow_succ]; ring
        _ = _ := rfl
    rw [le_div_iff₀ (pow_pos (ha y) 2)]
    calc ‖f i z‖ * (SequenceAverages.a0 S * aB S y) ^ 2
        ≤ ‖f i z‖ * ((S.L : ℝ) * vectorBlockSpacing S z) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha y).le hb 2) (norm_nonneg _)
      _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing S z ^ 2 * ‖f i z‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * m := mul_le_mul_of_nonneg_left (hf i z) (sq_nonneg _)
  refine retained_local_holder_norm_le V _ (fun _ ↦ zero_le_one) 0 (-2) f
    (fun y ↦ (S.L : ℝ) ^ 2 * m / (SequenceAverages.a0 S * aB S y) ^ 2)
    (fun y ↦ 3 * ((S.L : ℝ) ^ 2 * m / (SequenceAverages.a0 S * aB S y) ^ 2)) _
    (fun y ↦ by positivity) (fun y ↦ by positivity) hval (fun y i z z' π hz hz' _ hd hπ ↦ ?_) fun y ↦ ?_
  · rw [Real.rpow_zero, one_mul]
    have h₁ := hTrans y z π (Or.inl hz) hπ.1 (by rw [hπ.2.2]; exact hd) (f i z')
    have h₂ := norm_sub_le (Ad (V.hol π) (f i z')) (f i z)
    linarith only [h₁, h₂, hval y i z hz, hval y i z' hz']
  · have h₁ : (SequenceAverages.a0 S * aB S y) ^ 2 *
        ((S.L : ℝ) ^ 2 * m / (SequenceAverages.a0 S * aB S y) ^ 2) = (S.L : ℝ) ^ 2 * m :=
      mul_div_cancel₀ _ (pow_pos (ha y) 2).ne'
    rw [neg_neg, Real.rpow_two, one_mul]
    linarith only [h₁]

section Congruence

variable {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (A : Form1 N n) (l : Form0 N n) {K K' : Form2 N n}
  {p p' : Form1 N n} {x : Site n}

omit [NeZero N] in
/-- The function of the vertex at `x` contains `K` at the sites within the distance `2` of `x` and `p` at `x`. -/
theorem k0V_congr_near (hK : ∀ μ ν z, Blocks.d1 x z ≤ 2 → K μ ν z = K' μ ν z) (hp : ∀ μ, p μ x = p' μ x) :
    k0V a U A l K 0 p x = k0V a U A l K' 0 p' x := by
  have h₀ : ∀ μ ν, K μ ν x = K' μ ν x := fun μ ν ↦ hK μ ν x (by rw [Transports.d1_self]; omega)
  have h₂ : ∀ μ ν κ ι, K μ ν (x - unit n κ - unit n ι) = K' μ ν (x - unit n κ - unit n ι) :=
    fun μ ν κ ι ↦ hK μ ν _ ((Transports.d1_triangle x (x - unit n κ) _).trans
      (Nat.add_le_add (WalkLocal.d1_sub_unit_le x κ) (WalkLocal.d1_sub_unit_le (x - unit n κ) ι)))
  simp only [k0V, k0K, kappaT, h₀, h₂, hp]

omit [NeZero N] in
/-- The one-form of the vertex at `x` contains `K` at the sites within the distance `2` of `x` and `p` at `x`. -/
theorem kV_congr_near (hK : ∀ μ ν z, Blocks.d1 x z ≤ 2 → K μ ν z = K' μ ν z) (hp : ∀ μ, p μ x = p' μ x)
    (κ : Fin 4) : kV a U A l K 0 p κ x = kV a U A l K' 0 p' κ x := by
  have h₀ : ∀ μ ν, K μ ν x = K' μ ν x := fun μ ν ↦ hK μ ν x (by rw [Transports.d1_self]; omega)
  have h₁ : ∀ μ ν ι, K μ ν (x - unit n ι) = K' μ ν (x - unit n ι) :=
    fun μ ν ι ↦ hK μ ν _ ((WalkLocal.d1_sub_unit_le x ι).trans one_le_two)
  simp only [kV, kK1, kK2, h₀, h₁, hp]

omit [NeZero N] in
/-- The form `m̃` of the vertex at `x` contains `K` at the sites within the distance `2` of `x` and `p` at `x`. -/
theorem mTilde_congr_near (hK : ∀ μ ν z, Blocks.d1 x z ≤ 2 → K μ ν z = K' μ ν z) (hp : ∀ μ, p μ x = p' μ x)
    (κ : Fin 4) : mTilde a U K 0 p (Ds2 a U K + D0 a U 0 + p) l κ x =
      mTilde a U K' 0 p' (Ds2 a U K' + D0 a U 0 + p') l κ x := by
  have h₀ : ∀ μ ν, K μ ν x = K' μ ν x := fun μ ν ↦ hK μ ν x (by rw [Transports.d1_self]; omega)
  have h₁ : ∀ μ ν ι, K μ ν (x - unit n ι) = K' μ ν (x - unit n ι) :=
    fun μ ν ι ↦ hK μ ν _ ((WalkLocal.d1_sub_unit_le x ι).trans one_le_two)
  have h₂ : ∀ μ ν ι, Dbw a U ι (K μ ν) x = Dbw a U ι (K' μ ν) x := fun μ ν ι ↦ by
    simp only [Dbw, h₀, h₁]
  have h₃ : (Ds2 a U K + D0 a U 0 + p) κ x = (Ds2 a U K' + D0 a U 0 + p') κ x := by
    simp only [Pi.add_apply, Ds2, h₂, hp]
  simp only [mTilde, h₀, h₂, h₃, hp]

end Congruence

/-- The constant of the bounds of the vertex. -/
def vertexConstant (S : SeqDom) (r B₀ : ℝ) : ℝ :=
  let EL := (S.L : ℝ) ^ 10 * Real.exp (r * (S.L : ℝ) ^ 4)
  let Bg := (S.L : ℝ) ^ (4 : ℝ) * B₀ * S.toContSeq.c1 (1 / 2) (r / 2)
  3 * 400 * (EL ^ 3 * (1 + Bg) * (1 + 8 * EL * (1 + Bg))) * (4 * (S.L : ℝ) ^ 2)

theorem vertexConstant_nonneg (S : SeqDom) {r B₀ : ℝ} (hB₀ : 0 ≤ B₀) : 0 ≤ vertexConstant S r B₀ := by
  unfold vertexConstant Summation.ContSeq.c1
  positivity

/-- **The vertex at a site, with the bounds of the current near the site** (Core, the estimates (a)–(d) after
`eq:commutator-leibniz`): if `b(z)²‖K(z)‖ ≤ m` within the distance `2` of `x` and `b(x)³‖p(x)‖ ≤ m`, then the
one-form, the function and the form `m̃` of the vertex of `D^*K + p` at `x` are at most a multiple of `m` times
the field norm of the form `A`, in every weight of the rate `r/8`. -/
theorem HasBaseOperators.vertex_local_le {L : ℕ} {C : BaseConstants N L} {ΩD : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {X J : Form1 N (SequenceAverages.N0 S)} {α₁ β γ : ℝ}
    (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) {w : Bp S → ℝ} (hw : landauWeightOfRate (C.P.rate / 8) w)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ z, A μ z ∈ G.lieC)
    {K : Form2 N (SequenceAverages.N0 S)} (hKLie : ∀ μ ν z, K μ ν z ∈ G.lieC)
    {p : Form1 N (SequenceAverages.N0 S)} (hpLie : ∀ μ z, p μ z ∈ G.lieC)
    {m : ℝ} (hm : 0 ≤ m) {x : Site (SequenceAverages.N0 S)}
    (hK : ∀ μ ν z, Blocks.d1 x z ≤ 2 → vectorBlockSpacing S z ^ 2 * ‖K μ ν z‖ ≤ m)
    (hp : ∀ μ, vectorBlockSpacing S x ^ 3 * ‖p μ x‖ ≤ m)
    {V : Config N (SequenceAverages.N0 S)} (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    {l : Form0 N (SequenceAverages.N0 S)}
    (hl : l = dirichletGaugeFunction S hG
      (⟨fun _ ↦ True, fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ), V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) A) :
    (∀ μ, landauSiteWeight w x * vectorBlockSpacing S x ^ 3 * ‖kV (aC S) V A l K 0 p μ x‖ ≤
      vertexConstant S C.P.rate (C.P.coefficient N) * m * landauFieldNorm V w A) ∧
    landauSiteWeight w x * vectorBlockSpacing S x ^ 4 *
        ‖piF0 hG (S.ef ⁻¹' ΩD) (k0V (aC S) V A l K 0 p) x‖ ≤
      vertexConstant S C.P.rate (C.P.coefficient N) * m * landauFieldNorm V w A ∧
    ∀ μ, landauSiteWeight w x * vectorBlockSpacing S x ^ 3 *
        ‖mTilde (aC S) V K 0 p (Ds2 (aC S) V K + D0 (aC S) V 0 + p) l μ x‖ ≤
      vertexConstant S C.P.rate (C.P.coefficient N) * m * landauFieldNorm V w A := by
  classical
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hprop := hc.propagator (1 / 2) (by norm_num) (by norm_num)
  have hcomplex := hc.complex
  have htrans := hc.transports
  have hplaq := hc.plaquettes
  have havg := hc.scalarAverage
  have hsize := hc.size
  have hbounds := hprop.bounds
  have hinv := hprop.invertible
  rw [← hV] at hcomplex htrans hplaq havg hbounds hinv
  have hr : 0 < C.P.rate := C.rate_pos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hL₁ (zero_le_one.trans hL₁)
    linarith only [h₁, hsize, hL₁, pow_two (S.L : ℝ)]
  have hscale : 4 * Real.log S.L ≤ C.P.rate / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h₁ := (div_le_iff₀ hr).1 hc.logRadius
    linarith only [h₁]
  have hsum := retained_global_row_sum hr hc.separation (le_refl (C.P.rate / 2))
  have hc₀ : 0 ≤ S.toContSeq.c1 (1 / 2) (C.P.rate / 2) := by unfold Summation.ContSeq.c1; positivity
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  -- the current near `x`
  obtain ⟨K', hK'⟩ : ∃ K' : Form2 N (SequenceAverages.N0 S), K' =
    fun μ ν z ↦ if Blocks.d1 x z ≤ 2 then K μ ν z else 0 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Form1 N (SequenceAverages.N0 S), p' =
    fun μ z ↦ if z = x then p μ z else 0 := ⟨_, rfl⟩
  have hKK : ∀ μ ν z, Blocks.d1 x z ≤ 2 → K μ ν z = K' μ ν z := fun μ ν z hz ↦ by rw [hK']; exact (ite_eq_left hz).symm
  have hpp : ∀ μ, p μ x = p' μ x := fun μ ↦ by rw [hp']; exact (ite_eq_left rfl).symm
  have hK'Lie : ∀ μ ν z, K' μ ν z ∈ G.lieC := fun μ ν z ↦ by
    rw [hK']; dsimp only; split_ifs
    · exact hKLie μ ν z
    · exact h0
  have hp'Lie : ∀ μ z, p' μ z ∈ G.lieC := fun μ z ↦ by
    rw [hp']; dsimp only; split_ifs
    · exact hpLie μ z
    · exact h0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * (S.L : ℝ) ^ 2 * m := ⟨_, rfl⟩
  have hmM : m ≤ M := by
    rw [hM]
    exact le_mul_of_one_le_left hm (by linarith only [one_le_pow₀ (n := 2) hL₁])
  have hK'n : landauLocalHolderNorm V (fun _ ↦ 1) 0 (-2) (fun i : Fin 4 × Fin 4 ↦ K' i.1 i.2) ≤ M := by
    rw [hM]
    refine landauLocalHolderNorm_zero_le hRM htrans hm fun i z ↦ ?_
    rw [hK']; dsimp only; split_ifs with hz
    · exact hK i.1 i.2 z hz
    · rw [norm_zero, mul_zero]; exact hm
  have h0n : landauLocalHolderNorm V (fun _ ↦ 1) 0 (-2)
      (fun _ : Unit ↦ (0 : Form0 N (SequenceAverages.N0 S))) ≤ M := by
    rw [hM]
    refine landauLocalHolderNorm_zero_le hRM htrans hm fun i z ↦ ?_
    rw [Pi.zero_apply, norm_zero, mul_zero]; exact hm
  have hp'n : landauValueNorm (fun _ : Bp S ↦ 1) (-3) p' ≤ M := by
    refine landauValueNorm_le (fun _ : Bp S ↦ 1) (-3) p' fun i z ↦ ?_
    rw [show -(-3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change 1 * vectorBlockSpacing S z ^ 3 * ‖p' i z‖ ≤ M
    rw [one_mul, hp']; dsimp only; split_ifs with hz
    · rw [hz]; exact (hp i).trans hmM
    · rw [norm_zero, mul_zero]; exact hm.trans hmM
  have hγ : 0 ≤ M := hm.trans hmM
  obtain ⟨-, h₁, h₂⟩ := retained_landau_weak_sources_weighted_positive (S := S) hG hr hγ hbounds hinv hscale
    hsize C.coefficient_nonneg hc₀ hsum w hw htrans hcomplex havg hplaq A hA K' 0 p' hK'Lie (fun _ ↦ h0) hp'Lie
    hK'n h0n hp'n
  have h₃ := retained_landau_mTilde_weighted (S := S) hG hr hγ hbounds hscale hsize C.coefficient_nonneg hc₀ hsum
    w hw htrans hcomplex A hA K' 0 p' hK'n h0n hp'n
  have hconst : ∀ n : ℝ, vertexConstant S C.P.rate (C.P.coefficient N) * m * n =
      3 * 400 * (((S.L : ℝ) ^ 10 * Real.exp (C.P.rate * (S.L : ℝ) ^ 4)) ^ 3 *
        (1 + (S.L : ℝ) ^ (4 : ℝ) * C.P.coefficient N * S.toContSeq.c1 (1 / 2) (C.P.rate / 2)) *
        (1 + 8 * ((S.L : ℝ) ^ 10 * Real.exp (C.P.rate * (S.L : ℝ) ^ 4)) *
          (1 + (S.L : ℝ) ^ (4 : ℝ) * C.P.coefficient N * S.toContSeq.c1 (1 / 2) (C.P.rate / 2))) * M) * n :=
    fun n ↦ by rw [hM]; unfold vertexConstant; ring
  refine ⟨fun μ ↦ ?_, ?_, fun μ ↦ ?_⟩
  · have h₄ := (landauValue_sample_le w (-3) _ μ x).trans h₁
    rw [show -(-3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h₄
    rw [kV_congr_near (aC S) V A l hKK hpp μ, hconst, hl]
    exact h₄
  · have h₄ := (landauValue_sample_le w (-4) _ () x).trans h₂
    rw [show -(-4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h₄
    have h₅ : piF0 hG (S.ef ⁻¹' ΩD) (k0V (aC S) V A l K 0 p) x =
        piF0 hG (S.ef ⁻¹' ΩD) (k0V (aC S) V A l K' 0 p') x := by
      have h₆ := k0V_congr_near (aC S) V A l hKK hpp
      change (S.ef ⁻¹' ΩD).indicator (fun z ↦ piProj hG (k0V (aC S) V A l K 0 p z)) x =
        (S.ef ⁻¹' ΩD).indicator (fun z ↦ piProj hG (k0V (aC S) V A l K' 0 p' z)) x
      rw [Set.indicator_apply, Set.indicator_apply, h₆]
    rw [h₅, hconst, hl]
    exact h₄
  · have h₄ := (landauValue_sample_le w (-3) _ μ x).trans h₃
    rw [show -(-3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h₄
    rw [mTilde_congr_near (aC S) V l hKK hpp μ, hconst, hl]
    refine h₄.trans_eq ?_
    ring

end CoreLean.WilsonLoop
