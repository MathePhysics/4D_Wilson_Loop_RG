module

public import CoreLean.NearSumDs
public import CoreLean.NearStep7

@[expose] public section

/-! # `prop:near-pairs`, NP26: the bounds of `ℓ` and `𝐫_τ` near `□^{∼2}`

Proof of `prop:near-pairs`, `eq:near-linear-quadratic` on `□^{∼3}`: for `ℓ = Dφ(0)ΠB` and `𝐫_τ = φ(τΠB) − τℓ`, at a
fine point `y'` within `3a₀` of `□^{∼2}` (whose block centre lies in `□^{∼3}` and has the scale `j`, `near_geom`), and
with a bound `Σ ⩽ Σ₀` of the weighted sums at the points of `□^{∼3}`:
`a_j‖ℓ(y')‖`, `a_j²‖∇ℓ(y')‖`, `a_j³‖(D^*Dℓ)(y')‖ ⩽ B₆Σ₀` (`near_ell_bound`, `near_ell_bound_ds`) and
`a_j‖𝐫_τ(y')‖`, `a_j²‖∇𝐫_τ(y')‖`, `a_j³‖(D^*D𝐫_τ)(y')‖ ⩽ (B₆/(C_dε − ‖B‖))Σ₀²` for `τ ∈ [0, 1]`
(`near_remainder_bound`, `near_remainder_bound_ds`): `near_pointwise`.
With the abstract interpolations: the plaquettes and the currents of `e^{ia₀𝓗(τB)}` on `□^{∼2}` (`near_step7`).
* `near_pointwise`, `near_step7`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes
  SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **The bounds of `ℓ` and `𝐫_τ` near `□^{∼2}`** (see the module documentation). -/
theorem near_pointwise {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} {hj : j ≤ S.k} (hjn : j ≤ n) (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (hBl : ∀ d, B d ∈ G.lieC) (hR : ‖B‖ < Q.P.C_d * cubeEps S Q) {S0 : ℝ}
    (hSig : ∀ y : Bp (nearT S Q n k j hj), S.ef y.val ∈ cube3 S n k →
      ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖ ≤ S0)
    (y' z : Site (SequenceAverages.N0 S)) (hz : S.ef z ∈ cube2 S n k) (hyz : dist (S.ef y') (S.ef z) ≤ 3 * a0 S)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    sp S.L S.k j * ‖evalX y' (fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤ Q.P.B₆ * S0 ∧
    sp S.L S.k j ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y'
      (fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤ Q.P.B₆ * S0 ∧
    sp S.L S.k j ^ 3 * ‖dsX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y'
      (fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤ Q.P.B₆ * S0 ∧
    sp S.L S.k j * ‖evalX y' (nearφ c ((τ : ℂ) • nearPi c B) - (τ : ℂ) • fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2 ∧
    sp S.L S.k j ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y'
      (nearφ c ((τ : ℂ) • nearPi c B) - (τ : ℂ) • fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2 ∧
    sp S.L S.k j ^ 3 * ‖dsX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y'
      (nearφ c ((τ : ℂ) • nearPi c B) - (τ : ℂ) • fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2 := by
  obtain ⟨hb3, -, hsc⟩ := near_geom S Q hn k hM hj hjn y' z hz hyz
  let y : Bp (nearT S Q n k j hj) := ⟨bc (nearT S Q n k j hj).toDomSeq y', SFBounds.bc_mem_detB (nearT S Q n k j hj) y'⟩
  have hx : bc (nearT S Q n k j hj).toDomSeq y' = y.val := rfl
  have hscy : (nearT S Q n k j hj).toDomSeq.sc y.val = j := hsc
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  set Sg := ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖ with hSgdef
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun cb _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hSg := hSig y hb3
  have hB6 := Q.P.B₆_nonneg
  have hR0 : 0 < Q.P.C_d * cubeEps S Q - ‖B‖ := by linarith only [hR]
  have hM0 : 0 ≤ Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) := div_nonneg hB6 hR0.le
  have hl : Q.P.B₆ * Sg ≤ Q.P.B₆ * S0 := mul_le_mul_of_nonneg_left hSg hB6
  have hq : Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * Sg ^ 2 * τ ^ 2 ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2 := by
    have h1 : Sg ^ 2 ≤ S0 ^ 2 := pow_le_pow_left₀ hSg0 hSg 2
    have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0 hτ1
    calc Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * Sg ^ 2 * τ ^ 2
        ≤ Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hM0) h2 (by positivity) (by positivity)
      _ = _ := mul_one _
  have hE := near_ell_bound c B hBl y y' hx
  have hEd := near_ell_bound_ds c B hBl y y' hx
  have hRm := near_remainder_bound c B hBl hR y y' hx hτ0 hτ1
  have hRd := near_remainder_bound_ds c B hBl hR y y' hx hτ0 hτ1
  rw [hscy, hone] at hE hEd hRm hRd
  rw [← hSgdef] at hE hEd hRm hRd
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (pow_nonneg (Lattices.sp_pos S.Lpos _).le 2) (norm_nonneg _))).trans
      (hE.trans hl),
    (le_add_of_nonneg_left (mul_nonneg (Lattices.sp_pos S.Lpos _).le (norm_nonneg _))).trans (hE.trans hl),
    hEd.trans hl, hRm.1.trans hq, hRm.2.trans hq, hRd.trans hq⟩

/-- **Step 7: the plaquettes and the currents of `e^{ia₀𝓗(τB)}` on `□^{∼2}`** (`prop:near-pairs`, "The interpolation in
`τ`"): with `Λ = B₆Σ₀` and `Ρ = (B₆/(C_dε − ‖B‖))Σ₀²`, for `τ ∈ [0, 1]`, at a plaquette with its corners in `□^{∼2}`
`|e^{ia₀𝓗(τB)}(∂p) − id| ⩽ |e^{ia₀𝓗(B)}(∂p) − id| + 2(2(a₀/a_j)²Ρ + (4a₀(Λ + Ρ)/a_j)²)`, and at a bond whose six
plaquettes have their corners in `□^{∼2}`
`a_j³‖J(e^{ia₀𝓗(τB)})‖ ⩽ a_j³‖J(e^{ia₀𝓗(B)})‖ + 2(Ρ + a_j³𝐅₀)`, `𝐅₀ = 512N((M₀ + a₀M₁)M₁ + M₀³)`,
`M₀ = (Λ + Ρ)/a_j`, `M₁ = (Λ + Ρ)/a_j²` (`interp_plaq_abstract`, `interp_current_abstract` at `h'_τ = φ(τΠB)`,
`near_pointwise`; `e^{ia₀𝓗(τB)} = e^{ia₀h'_τ}` on the bonds of `□^{∼4}`, `nearE_eq_moveφ`, `nearPi_smul`). -/
theorem near_step7 {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hR₁₂ : 22 + 5 * Q.P.R₁ ≤ Q.P.R₂) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k} (hjn : j ≤ n) (c : NearChart S Q n k j hj)
    (B : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hR : ‖B‖ < Q.P.C_d * cubeEps S Q) {S0 : ℝ}
    (hS0 : 0 ≤ S0)
    (hSig : ∀ y : Bp (nearT S Q n k j hj), S.ef y.val ∈ cube3 S n k →
      ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖ ≤ S0)
    (hsmall : 4 * a0 S * (Q.P.B₆ * S0 + Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) ≤ sp S.L S.k j)
    (hsm2 : a0 S * ((Q.P.B₆ * S0 + Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) / sp S.L S.k j) ≤
      1 / (48 * Real.sqrt N))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∀ μ ν x, PlaqIn (fineSet S (cube2 S n k)) μ ν x →
      hs ((plaq (nearE (S := S) c ((τ : ℂ) • B)) μ ν x : Mat) - 1) ≤
        hs ((plaq (nearE (S := S) c B) μ ν x : Mat) - 1) +
          2 * (2 * (a0 S / sp S.L S.k j) ^ 2 * (Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) +
            (4 * a0 S * (Q.P.B₆ * S0 + Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) / sp S.L S.k j) ^ 2)) ∧
    (∀ μ x, SupportCont.Six (PlaqIn (fineSet S (cube2 S n k))) μ x →
      sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c ((τ : ℂ) • B)) μ x‖ ≤
        sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B) μ x‖ +
          2 * (Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2 + sp S.L S.k j ^ 3 * (512 * N *
            (((Q.P.B₆ * S0 + Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) / sp S.L S.k j +
              a0 S * ((Q.P.B₆ * S0 + Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) / sp S.L S.k j ^ 2)) *
              ((Q.P.B₆ * S0 + Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) / sp S.L S.k j ^ 2) +
              ((Q.P.B₆ * S0 + Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2) / sp S.L S.k j) ^ 3)))) := by
  -- the constants
  set Λ := Q.P.B₆ * S0 with hΛdef
  set Ρ := Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * S0 ^ 2 with hΡdef
  set aj := sp S.L S.k j with hajdef
  have haj : 0 < aj := Lattices.sp_pos S.Lpos j
  have ha0 := a0_pos S
  have hR0 : 0 < Q.P.C_d * cubeEps S Q - ‖B‖ := by linarith only [hR]
  have hΛ : 0 ≤ Λ := mul_nonneg Q.P.B₆_nonneg hS0
  have hΡ : 0 ≤ Ρ := mul_nonneg (div_nonneg Q.P.B₆_nonneg hR0.le) (sq_nonneg _)
  -- the field `h'_t = φ(tΠB)` and its parts
  set h : ℝ → Form1 N (SequenceAverages.N0 S) := fun t => nearφ c ((t : ℂ) • nearPi c B) with hhdef
  set ℓ := fderiv ℂ (nearφ c) 0 (nearPi c B) with hℓdef
  set r : ℝ → Form1 N (SequenceAverages.N0 S) := fun t => h t - (t : ℂ) • ℓ with hrdef
  have hrep : ∀ t κ z, h t κ z = (t : ℂ) • ℓ κ z + r t κ z := fun t κ z => by
    simp only [hrdef, Pi.sub_apply, Pi.smul_apply]; abel
  set R := fineSet S (cube2 S n k) with hRdef
  have hpt := fun (z : Site (SequenceAverages.N0 S)) (hz : z ∈ R) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) =>
    near_pointwise Q hM hn k hjn c B hBl hR hSig z z hz (by rw [dist_self]; positivity) ht0 ht1
  -- `e^{ia₀𝓗(tB)} = e^{ia₀h'_t}` on the bonds of `□^{∼4}`
  have h24 : ∀ z, z ∈ R → S.ef z ∈ cube4 S n k := fun z hz =>
    tildeIter_mono S _ (stepCube S n k) (by norm_num : 2 ≤ 4) hz
  have hagree : ∀ t : ℝ, ∀ κ z, z ∈ R → z + unit _ κ ∈ R →
      nearE (S := S) c ((t : ℂ) • B) κ z = AverageHolo.moveC RelativeAverage.oneC ((aC S) • h t) κ z :=
    fun t κ z hz hz' => by
      rw [nearE_eq_moveφ Q hM hR₁₂ hn k c _ κ z (h24 z hz) (h24 _ hz'), nearPi_smul]
  have hagree1 : ∀ κ z, z ∈ R → z + unit _ κ ∈ R →
      nearE (S := S) c B κ z = AverageHolo.moveC RelativeAverage.oneC ((aC S) • h 1) κ z := fun κ z hz hz' => by
    have := hagree 1 κ z hz hz'
    rwa [Complex.ofReal_one, one_smul] at this
  have hplaqE : ∀ (E E' : Config N (SequenceAverages.N0 S)) μ ν x, PlaqIn R μ ν x →
      (∀ κ z, z ∈ R → z + unit _ κ ∈ R → E κ z = E' κ z) → plaq E μ ν x = plaq E' μ ν x := by
    intro E E' μ ν x ⟨h0, h1, h2, h3⟩ hEE
    have h3' : x + unit _ ν + unit _ μ ∈ R := by rwa [add_right_comm]
    rw [plaq_eq, plaq_eq, hEE μ x h0 h1, hEE ν _ h1 h3, hEE μ _ h2 h3', hEE ν x h0 h2]
  refine ⟨fun μ ν x hp => ?_, fun μ x h6 => ?_⟩
  · -- the plaquettes
    rw [hplaqE _ _ μ ν x hp (hagree τ), hplaqE _ _ μ ν x hp hagree1]
    exact interp_plaq_abstract ha0 haj h ℓ r R hΛ hΡ (fun t κ z _ => hrep t κ z) (fun z hz => (hpt z hz 0 le_rfl zero_le_one).1)
      (fun t ht0 ht1 z hz => (hpt z hz t ht0 ht1).2.2.2.1) (fun t ht0 ht1 z hz => (hpt z hz t ht0 ht1).2.2.2.2.1)
      hsmall hτ0 hτ1 μ ν x hp
  · -- the currents
    have hBA : ∀ t : ℝ, SupportCont.Six (SupportCont.BondsAgree (nearE (S := S) c ((t : ℂ) • B))
        (AverageHolo.moveC RelativeAverage.oneC ((aC S) • h t))) μ x := fun t ν hν => by
      have hpq : ∀ y, PlaqIn R ν μ y → SupportCont.BondsAgree (nearE (S := S) c ((t : ℂ) • B))
          (AverageHolo.moveC RelativeAverage.oneC ((aC S) • h t)) ν μ y := fun y ⟨h0, h1, h2, h3⟩ => by
        have h3' : y + unit _ μ + unit _ ν ∈ R := by rwa [add_right_comm]
        exact ⟨hagree t ν y h0 h1, hagree t μ _ h1 h3, hagree t ν _ h2 h3', hagree t μ y h0 h2⟩
      exact ⟨hpq x (h6 ν hν).1, hpq _ (h6 ν hν).2⟩
    have hJτ := SupportCont.current_local (aC S) hG _ _ μ x (hBA τ)
    have hJ1 : current (aC S) hG (nearE (S := S) c B) μ x =
        current (aC S) hG (AverageHolo.moveC RelativeAverage.oneC ((aC S) • h 1)) μ x := by
      have := SupportCont.current_local (aC S) hG _ _ μ x (hBA 1)
      rwa [Complex.ofReal_one, one_smul] at this
    rw [hJτ, hJ1]
    -- the bounds of `h'_t` at the points of `□^{∼2}`
    have hvb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ κ y, y ∈ R → ‖h t κ y‖ ≤ (Λ + Ρ) / aj := fun t ht0 ht1 κ y hy => by
      rw [hrep t κ y]
      obtain ⟨hl, -, -, hr1, -, -⟩ := hpt y hy t ht0 ht1
      have e1 : ‖ℓ κ y‖ ≤ Λ / aj := by
        rw [le_div_iff₀ haj, mul_comm]
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (evalX y ℓ) κ) haj.le).trans hl
      have e2 : ‖r t κ y‖ ≤ Ρ / aj := by
        rw [le_div_iff₀ haj, mul_comm]
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (evalX y (r t)) κ) haj.le).trans hr1
      calc ‖(t : ℂ) • ℓ κ y + r t κ y‖ ≤ ‖(t : ℂ) • ℓ κ y‖ + ‖r t κ y‖ := norm_add_le _ _
        _ ≤ 1 * (Λ / aj) + Ρ / aj := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
            gcongr
        _ = (Λ + Ρ) / aj := by ring
    have hgb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y, y ∈ R → ∀ i ι,
        ‖Dfw (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) i (h t ι) y‖ ≤ (Λ + Ρ) / aj ^ 2 :=
      fun t ht0 ht1 y hy i ι => by
      obtain ⟨-, hgl, -, -, hgr, -⟩ := hpt y hy t ht0 ht1
      have e : gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y (h t) =
          (t : ℂ) • gradX (aC S) RelativeAverage.oneC y ℓ + gradX (aC S) RelativeAverage.oneC y (r t) := by
        have e' : h t = (t : ℂ) • ℓ + r t := by simp only [hrdef]; abel
        rw [e', map_add, map_smul]
      have h1 : ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y (h t)‖ ≤
          (Λ + Ρ) / aj ^ 2 := by
        rw [e, le_div_iff₀ (by positivity)]
        have hgl' : ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y ℓ‖ * aj ^ 2 ≤ Λ := by
          rw [mul_comm]; exact hgl
        have hgr' : ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y (r t)‖ * aj ^ 2 ≤ Ρ := by
          rw [mul_comm]; exact hgr
        calc ‖(t : ℂ) • gradX (aC S) RelativeAverage.oneC y ℓ + gradX (aC S) RelativeAverage.oneC y (r t)‖ * aj ^ 2
            ≤ (‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y ℓ‖ +
              ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y (r t)‖) * aj ^ 2 := by
              gcongr
              refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
              exact mul_le_of_le_one_left (norm_nonneg _) ht1
          _ ≤ Λ + Ρ := by nlinarith only [hgl', hgr']
      exact (norm_le_pi_norm (gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) y (h t))
        (i, ι)).trans h1
    -- the points of the six plaquettes
    have hmem : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
        y ∈ R ∧ y + unit _ ν ∈ R ∧ y + unit _ μ ∈ R := fun ν hν y hy => by
      obtain ⟨⟨a1, a2, a3, -⟩, ⟨b1, b2, b3, -⟩⟩ := h6 ν hν
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact ⟨a1, a2, a3⟩
      · rw [Finset.mem_singleton] at hy'
        subst hy'
        exact ⟨b1, b2, b3⟩
    have hlie : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ κ z, h t κ z ∈ G.lieC := fun t ht0 ht1 κ z => by
      obtain ⟨-, hAll⟩ := c.inner
      have hBt : ∀ d, ((t : ℂ) • nearPi c B) d ∈ G.lieC :=
        fun d => (G.lieCSubmodule hG).smul_mem _ (nearPi_mem c B hBl d)
      have hnt : ‖(t : ℂ) • nearPi c B‖ ≤ Q.P.C_d * cubeEps S Q := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans ((norm_nearPi_le c B).trans hR.le)
      obtain ⟨-, hP, -⟩ := hAll _ hBt hnt
      have e := congrFun (congrFun hP κ) z
      have hm := QLieC.piF1_mem hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' nearΩ S Q n k j hj)
        (nearφ (S := S) c ((t : ℂ) • nearPi c B)) κ z
      exact (congrArg (fun X => X ∈ G.lieC) e).mp hm
    have hM0 : 0 ≤ (Λ + Ρ) / aj := by positivity
    have hM1 : 0 ≤ (Λ + Ρ) / aj ^ 2 := by positivity
    exact interp_current_abstract hG ha0 haj h ℓ μ x hM0 hM1 hsm2 hlie
      (fun t ht0 ht1 ν hν y hy => by
        obtain ⟨hy0, hyν, hyμ⟩ := hmem ν hν y hy
        exact ⟨hvb t ht0 ht1 ν y hy0, hvb t ht0 ht1 μ y hy0, hvb t ht0 ht1 μ _ hyν, hvb t ht0 ht1 ν _ hyμ⟩)
      (fun t ht0 ht1 ν hν y hy => by
        obtain ⟨hy0, -, -⟩ := hmem ν hν y hy
        exact ⟨hgb t ht0 ht1 y hy0 ν μ, hgb t ht0 ht1 y hy0 μ ν⟩)
      (fun t ht0 ht1 ν hν => hgb t ht0 ht1 _ (hmem ν hν _ (by simp)).1 ν ν)
      (fun t ht0 ht1 => by
        obtain ⟨ν₀, hν₀⟩ : ∃ ν : Fin 4, ν ≠ μ := by
          by_cases h0 : μ = 0
          · exact ⟨1, by rw [h0]; decide⟩
          · exact ⟨0, fun e => h0 e.symm⟩
        have hx : x ∈ R := (hmem ν₀ hν₀ x (by simp)).1
        have := (hpt x hx t ht0 ht1).2.2.2.2.2
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ μ) (by positivity)).trans this)
      hτ0 hτ1

end RetainedSmallField
end CoreLean

end
