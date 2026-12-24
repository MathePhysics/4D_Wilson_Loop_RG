module

public import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
public import CoreLean.WilsonLoop.Core.JacobianTerm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.TraceLogRestrict

@[expose] public section

/-!
# The holomorphy of `𝗓_c` — `lem:jacobian-factor`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:jacobian-factor`(iii)) says that for a
fixed gauge field `V`, the number `𝗓_c(e^{iX}V) = -tr log (I + E_c)` (`jacobianTerm`) is a
holomorphic function of the form `X` with values in `𝔤^c`.  Its proof: with the gauge
transformation `u` of `V` alone, `E_c = F(Ψ(X^u, A))` is holomorphic in `X`, and so is
`tr log (I + E_c)`.

Here the gauge is held fixed through its value `w = u(z_c)` only: along a holomorphic family of
configurations with a common gauge value `w` (`IsJacobianGauge`), `E_c = L⁴ q_c Ad_w⁻¹ - I` is a
holomorphic family of maps of the matrices which preserve `𝔤^c` with a norm of at most `1/4`
there, so that `-tr log (I + E_c|_{𝔤^c})` is holomorphic
(`DifferentiableOn.traceLogOneAdd_restrict`), and it is `𝗓_c` by the independence of the gauge
(`IsJacobianGauge.jacobianTerm_eq`).  For `e^{iB}V`, the value `u(z_c)` of the gauge of `V` is a
gauge of `e^{iB}V` (`IsNearTrivialWith.isJacobianGauge_moveC`), and `q_c(e^{iB}V)` is analytic in
`B` (`analyticAt_smul_unitQc_comp`).

## Main definitions

* `CoreLean.WilsonLoop.jacobianHoloRadius r L`: `min (1/10) ((4/3) r_0²/(32 L³))`, a constant
  `c_um` for `lem:jacobian-factor`(iii), of the domain `‖X‖_c + ρ < c_um` of the holomorphy.  It is
  not the Core's value of `lem:unit-maps`; the statement is existential in `c_um`.

## Main statements

* `DifferentiableOn.jacobianDefect`: `E_c = L⁴ q Ad_w⁻¹ - I` is holomorphic along a holomorphic
  family of maps `q`, at a fixed `w`.
* `CoreLean.WilsonLoop.differentiableOn_jacobianTermWith`: `-tr log (I + E_c)` at a fixed gauge
  value is holomorphic along a holomorphic family of maps `q`;
  `differentiableOn_jacobianTerm_of_isJacobianGauge`: so is `𝗓_c` along a family of
  configurations with a common gauge value.
* `CoreLean.WilsonLoop.IsNearTrivialWith.isJacobianGauge_moveC`: under the hypothesis of
  `lem:unit-average-bond` with a form with values in `𝔤^c`, `u(z_c)` is a gauge of
  `lem:jacobian-factor`(i) for `e^{iB}V`, for `B` with values in `𝔤^c` and `‖B‖_c + ρ < c_um`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.differentiableOn_jacobianTerm_moveC`: `𝗓_c(e^{iB(p)}V)`
  is holomorphic along a holomorphic family of forms `B(p)` with values in `𝔤^c` and
  `‖B(p)‖_c + ρ < c_um`.
* `CoreLean.WilsonLoop.exists_differentiableOn_jacobianTerm_moveC`: `lem:jacobian-factor`(iii).

## Implementation notes

* **The gauge.**  The Core's `u` enters `E_c` through `u(z_c)` only (`IsJacobianGauge`), and the
  moved configuration `e^{iB}V` satisfies the hypothesis of `lem:unit-average-bond` with the same
  `u` (`IsNearTrivialWith.move`): the form `Ψ(B^u, A)` of the Core's proof appears only there.
  The holomorphy of `q_c` is that of the configuration `e^{iB}V` (`analyticAt_smul_unitQc_comp`),
  so that the holomorphy of `Ψ` is not needed.
* **The constant.**  `‖B‖_c + ρ < 1/10` is what upstream's `psi_mem` needs for `Ψ(B^u, A)` to have
  values in `𝔤^c`, and `‖B‖_c + ρ < (4/3) r_0²/(32 L³)` puts the radius `(3/2)(‖B‖_c + ρ)` of the
  moved hypothesis within the radius `r_0²/(16 L³)` of `IsNearTrivialWith.isJacobianGauge`.

## References

* Core, `lem:jacobian-factor`(i), (iii), `lem:unit-average-bond`(i), `lem:product`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open RelativeAverage AverageHolo

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {c : Fin 4 × Site m}

/-! ### Holomorphic families at a fixed gauge value -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {s : Set P}
  {w : (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero (L * m)] in
/-- `E_c = L⁴ q Ad_w⁻¹ - I` is holomorphic along a holomorphic family of maps `q`, at a fixed
`w`. -/
theorem _root_.DifferentiableOn.jacobianDefect {q : P → Mat →L[ℂ] Mat}
    (hq : DifferentiableOn ℂ q s) : DifferentiableOn ℂ (fun p ↦ jacobianDefect L (q p) w) s := by
  have h : DifferentiableOn ℂ (fun p ↦ q p ∘L AdL w⁻¹) s :=
    hq.clm_comp (differentiableOn_const (AdL w⁻¹))
  exact (h.const_smul ((L : ℂ) ^ 4)).sub_const 1

include hG in
omit [NeZero (L * m)] in
/-- **`-tr log (I + E_c)` at a fixed gauge value is holomorphic** (Core, the proof of
`lem:jacobian-factor`(iii)) along a holomorphic family of maps `q` for which `w` is a gauge of
`lem:jacobian-factor`(i): `E_c` restricted to `𝔤^c` (`jacobianMap`) agrees with the holomorphic
family `L⁴ q Ad_w⁻¹ - I` of maps of the matrices and has a norm of at most `1/4`
(`DifferentiableOn.traceLogOneAdd_restrict`). -/
theorem differentiableOn_jacobianTermWith {q : P → Mat →L[ℂ] Mat} (hq : DifferentiableOn ℂ q s)
    (hw : ∀ p ∈ s, IsJacobianGauge G L (q p) w) :
    DifferentiableOn ℂ (fun p ↦ jacobianTermWith hG L (q p) w) s := by
  refine (hq.jacobianDefect.traceLogOneAdd_restrict (R := fun p ↦ jacobianMap hG L (q p) w)
    (fun p hp ↦ jacobianMap_apply hG (hw p hp).mapsTo) fun p hp ↦
      ⟨1 / 4, by norm_num, fun Z ↦ (hw p hp).norm_apply_le Z Z.2⟩).neg.congr fun p _ ↦ ?_
  rfl

/-- **`𝗓_c` is holomorphic along a family of configurations with a common gauge value** (Core,
the proof of `lem:jacobian-factor`(iii)): if `q_c(V(p))` is holomorphic in `p` on `s` and a fixed
`w` is a gauge of `lem:jacobian-factor`(i) for every `V(p)`, `p ∈ s`, then `p ↦ 𝗓_c(V(p))` is
holomorphic on `s`: it is `-tr log (I + E_c)` at `w` there (`IsJacobianGauge.jacobianTerm_eq`,
`differentiableOn_jacobianTermWith`). -/
theorem differentiableOn_jacobianTerm_of_isJacobianGauge {V : P → Config N (L * m)}
    (hq : DifferentiableOn ℂ (fun p ↦ unitQc r L (V p) c) s)
    (hw : ∀ p ∈ s, IsJacobianGauge G L (unitQc r L (V p) c) w) :
    DifferentiableOn ℂ (fun p ↦ jacobianTerm hG r L (V p) c) s :=
  (differentiableOn_jacobianTermWith hG hq hw).congr fun p hp ↦ (hw p hp).jacobianTerm_eq hG

end Family

/-! ### The moved configurations `e^{iB}V` -/

variable (r L) in
/-- **A constant `c_um` for `lem:jacobian-factor`(iii)**: `min (1/10) ((4/3) r_0²/(32 L³))`.  It
is not the Core's value `min{r_0²/(1024 √N L⁴), ϱ_m/(256 L)}` of `lem:unit-maps`; the statement
`exists_differentiableOn_jacobianTerm_moveC` is existential in `c_um`.  Below it, `‖B‖_c + ρ` is
small enough for the form `Ψ(B^u, A)` of the moved configuration to have values in `𝔤^c`
(upstream's `psi_mem`), and for the radius `(3/2)(‖B‖_c + ρ)` of the moved
hypothesis (`IsNearTrivialWith.move`) to be at most `r_0²/(16 L³)`. -/
def jacobianHoloRadius : ℝ := min (1 / 10) (4 / 3 * unitNearRadius r L)

theorem jacobianHoloRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < jacobianHoloRadius r L := by
  have := unitRadius_pos hr hL
  have : (0 : ℝ) < L := Nat.cast_pos.2 hL
  exact lt_min (by norm_num) (by unfold unitNearRadius; positivity)

/-- **The radius of the real part lies below `c_um`**: `r_0²/(32 L³) < jacobianHoloRadius r L`,
so that a form `B` with `‖B‖_c` small enough satisfies `‖B‖_c + r_0²/(32 L³) < c_um`. -/
theorem unitNearRadius_lt_jacobianHoloRadius (hr : 0 < r) (hL : 0 < L) :
    unitNearRadius r L < jacobianHoloRadius r L := by
  have h₀ := unitRadius_pos hr hL
  have h₁ := unitRadius_le_one (r := r) hL
  have h₂ := unitNearRadius_le_unitRadius_div_32 hr hL
  have h₃ : 0 < unitNearRadius r L := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 hL
    unfold unitNearRadius
    positivity
  exact lt_min (by linarith) (by linarith)

theorem jacobianHoloRadius_le_one_div_ten : jacobianHoloRadius r L ≤ 1 / 10 :=
  min_le_left _ _

theorem three_div_two_mul_jacobianHoloRadius_le :
    3 / 2 * jacobianHoloRadius r L ≤ 2 * unitNearRadius r L := by
  have := min_le_right (1 / 10 : ℝ) (4 / 3 * unitNearRadius r L)
  rw [jacobianHoloRadius]
  linarith

variable {V : Config N (L * m)} {ρ : ℝ} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (L * m)}

include hG in
/-- **The moved configuration with the gauge of `V`** (Core, the first two steps of the proof of
`lem:jacobian-factor`): if `V` satisfies the hypothesis of `lem:unit-average-bond` at `c` with
`u`, a form `A` with values in `𝔤^c` and the radius `ρ`, and `B` has values in `𝔤^c` with
`‖B‖_c + ρ < c_um`, then `e^{iB}V` satisfies it with the same `u`, the form `Ψ(B^u, A)`, with
values in `𝔤^c` (`psi_mem`), and the radius `(3/2)(‖B‖_c + ρ) ≤ r_0²/(16 L³)`
(`IsNearTrivialWith.move`), so that `u(z_c)` is a gauge of `lem:jacobian-factor`(i) for `e^{iB}V`
(`IsNearTrivialWith.isJacobianGauge`). -/
theorem IsNearTrivialWith.isJacobianGauge_moveC (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hA : Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A)
    {B : Form1 N (L * m)} (hB : Form1.ValuedIn (blockPair L c.1 c.2) G.lieC B)
    (hBρ : blockNorm L c B + ρ < jacobianHoloRadius r L) :
    IsJacobianGauge G L (unitQc r L (moveC V B) c) (u (unitCentralBond L c).2) := by
  have hs : blockNorm L c B + ρ < 1 / 10 := hBρ.trans_le jacobianHoloRadius_le_one_div_ten
  refine (h.move (by linarith)).isJacobianGauge hG hr hL hm ?_ fun σ x hx hx' ↦ ?_
  · linarith [three_div_two_mul_jacobianHoloRadius_le (r := r) (L := L)]
  · have hb : (σ, x) ∈ Form1.bondsIn (blockPair L c.1 c.2) := ⟨hx, hx'⟩
    refine psi_mem hG (G.Ad_mem_lieC_of_mem_carrier (h.mem x hx) (hB σ x hx hx'))
      (hA σ x hx hx') ?_
    rw [show ‖AdF u B σ x‖ = ‖B σ x‖ from norm_AdL_apply (G.unitary _ (h.mem x hx)) (B σ x)]
    have hB' := Form1.norm_apply_le_supNormOn B hb
    have hA' := (Form1.norm_apply_le_supNormOn A hb).trans h.blockNorm_le
    simp only [blockNorm] at hs
    linarith

/-- **`q_c(e^{iB}V)` is analytic in `B`** (Core, `lem:unit-average-bond`(i)) along a family of
forms `B(p)` analytic at `p₀` with `‖B(p₀)‖_c < r_0`, under the hypothesis of
`lem:unit-average-bond` with a radius `ρ ≤ r_0`: the loops of `c` of `e^{iB(p₀)}V` lie strictly
inside the ball of radius `r_G` (`IsNearTrivialWith.avgLoopsLtAt_moveC`), and
`analyticAt_smul_unitQc_comp` applies. -/
theorem IsNearTrivialWith.analyticAt_unitQc_moveC {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ unitRadius r L) {B : P → Form1 N (L * m)}
    {p₀ : P} (hB : AnalyticAt ℂ B p₀) (hB₀ : blockNorm L c (B p₀) < unitRadius r L) :
    AnalyticAt ℂ (fun p ↦ unitQc r L (moveC V (B p)) c) p₀ := by
  have h' := (analyticAt_smul_unitQc_comp (V := fun p ↦ moveC V (B p)) hL hr.lt_one.le
    (fun σ x ↦ analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) hB σ x)
    (h.avgLoopsLtAt_moveC hr hL hm hρ hB₀)).const_smul (c := ((L : ℂ))⁻¹)
  refine h'.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Pi.smul_apply, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hL.pos.ne'), one_smul]

/-- **`𝗓_c(e^{iB}V)` is holomorphic in `B`** (Core, `lem:jacobian-factor`(iii)): under the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤^c` and the radius `ρ`,
`p ↦ 𝗓_c(e^{iB(p)}V)` is holomorphic on a set `s` on which the family of forms `B(p)` is
holomorphic,
with values in `𝔤^c` and `‖B(p)‖_c + ρ < c_um`.  On `s`, the value `u(z_c)` of the gauge of `V`
is a gauge for every `e^{iB(p)}V` (`IsNearTrivialWith.isJacobianGauge_moveC`), and `q_c(e^{iB(p)}V)`
is analytic in `B` (`IsNearTrivialWith.analyticAt_unitQc_moveC`). -/
theorem IsNearTrivialWith.differentiableOn_jacobianTerm_moveC {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hA : Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A)
    {B : P → Form1 N (L * m)} {s : Set P} (hB : DifferentiableOn ℂ B s)
    (hBg : ∀ p ∈ s, Form1.ValuedIn (blockPair L c.1 c.2) G.lieC (B p))
    (hBs : ∀ p ∈ s, blockNorm L c (B p) + ρ < jacobianHoloRadius r L) :
    DifferentiableOn ℂ (fun p ↦ jacobianTerm hG r L (moveC V (B p)) c) s := by
  have hN := unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos
  have hR := unitRadius_pos hr.pos hL.pos
  have hc := three_div_two_mul_jacobianHoloRadius_le (r := r) (L := L)
  have hρ0 : 0 ≤ ρ := (blockNorm_nonneg c A).trans h.blockNorm_le
  refine differentiableOn_jacobianTerm_of_isJacobianGauge hG (fun p hp ↦ ?_)
    fun p hp ↦ h.isJacobianGauge_moveC hG hr hL hm hA (hBg p hp) (hBs p hp)
  have hpB := hBs p hp
  have hB0 := blockNorm_nonneg c (B p)
  exact (h.analyticAt_unitQc_moveC hr hL hm (by linarith) (analyticAt_id (z := B p))
    (by rw [id]; linarith)).differentiableAt.comp_differentiableWithinAt p (hB p hp)

/-- **`𝗓_c(e^{iX}V)` is holomorphic in `X`** (Core, `lem:jacobian-factor`(iii)), with the
constant `c_um = jacobianHoloRadius r L`, which depends on `r` and `L` only: whenever `V` satisfies
the hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and the radius `ρ`,
the function `X ↦ 𝗓_c(e^{iX}V)` (`AverageHolo.moveC`) of the forms `X` with values in `𝔤^c` is
holomorphic on the open set of the `X` with `‖X‖_c + ρ < c_um`.  This is the Core's shape, with the
domain `α + ‖X‖_∞ ≤ c_um` of `lem:unit-maps`, `ρ` in place of `α`.

The constant is `c_um = min (1/10) ((4/3) r_0²/(32 L³))` (`jacobianHoloRadius`, positive by
`jacobianHoloRadius_pos`), not the Core's value of `lem:unit-maps`.  The Core's proof: with the
gauge transformation `u` of `V` alone, `E_c = F(Ψ(X^u, A))` is holomorphic in `X`, and so is the
trace of the series of `log (I + E_c)`, which converges uniformly for `‖E_c‖ ≤ 1/4`.  Here `u(z_c)`
is held fixed as a gauge of every `e^{iX}V`
(`IsNearTrivialWith.differentiableOn_jacobianTerm_moveC`). -/
theorem differentiableOn_jacobianTerm_moveC (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hV : IsRealNearTrivial L G V c ρ) :
    DifferentiableOn ℂ
      (fun X : Fin 4 → Site (L * m) → G.lieCSubmodule hG ↦
        jacobianTerm hG r L (AverageHolo.moveC V fun σ x ↦ (X σ x : Mat)) c)
      {X | blockNorm L c (fun σ x ↦ (X σ x : Mat)) + ρ < jacobianHoloRadius r L} := by
  obtain ⟨u, A, h, hA⟩ := hV
  let ι : (Fin 4 → Site (L * m) → G.lieCSubmodule hG) →L[ℂ] Form1 N (L * m) :=
    .piMap fun _ ↦ .piMap fun _ ↦ (G.lieCSubmodule hG).subtypeL
  exact h.differentiableOn_jacobianTerm_moveC hG hr hL hm
    (hA.mono_right fun _ ↦ GaugeGroup.lie_subset_lieC) (B := ι) ι.differentiableOn
    (fun X _ σ x _ _ ↦ (X σ x).2) fun X hX ↦ hX

/-- **`𝗓_c(e^{iX}V)` is holomorphic in `X`** (Core, `lem:jacobian-factor`(iii)), in the Core's
form: there is a constant `c_um > 0`, depending on `r` and `L` only, such that for every `V`
satisfying the hypothesis of `lem:unit-average-bond` at `c` with the radius `ρ`, the function
`X ↦ 𝗓_c(e^{iX}V)` is holomorphic on the set of the `X` with `‖X‖_c + ρ < c_um`.  The constant is
`jacobianHoloRadius r L` (`differentiableOn_jacobianTerm_moveC`). -/
theorem exists_differentiableOn_jacobianTerm_moveC (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) :
    ∃ c_um > 0, ∀ (V : Config N (L * m)) (ρ : ℝ), IsRealNearTrivial L G V c ρ →
      DifferentiableOn ℂ
        (fun X : Fin 4 → Site (L * m) → G.lieCSubmodule hG ↦
          jacobianTerm hG r L (AverageHolo.moveC V fun σ x ↦ (X σ x : Mat)) c)
        {X | blockNorm L c (fun σ x ↦ (X σ x : Mat)) + ρ < c_um} :=
  ⟨jacobianHoloRadius r L, jacobianHoloRadius_pos hr.pos hL.pos,
    fun _ _ hV ↦ differentiableOn_jacobianTerm_moveC hG hr hL hm hV⟩

end WilsonLoop

end CoreLean
