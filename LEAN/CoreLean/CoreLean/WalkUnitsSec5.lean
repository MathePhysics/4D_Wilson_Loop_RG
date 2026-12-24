/-
The Hölder bound of `lem:walk-units`(iii) for `ζ𝒟F𝒟'λ` in the frame of the local sequence of a cube (BALABAN_CORE.tex,
`eq:unit-second-bounds`, second line), for `λ` supported in `Δ̃(y')`, bounded by `Λ`, with the modulus `Λ_m` at the
scale `j(y')` and the exponent `β ≤ 1/2`, the output norm at the same exponent.

`ζ𝒟F𝒟'λ = ζ₁𝒟v₁ - ζ₁𝒟v₂ + ζ₂v₁ - ζ₂v₂`, `ζ₁ = ζh^𝒟`, `ζ₂ = ζ∂_𝒟h` (`eq:unit-leibniz`), `v₁ = G'𝒟'(hλ)`,
`v₂ = G'((∂_{𝒟'}h)T_{𝒟'}λ)`: the first term by `hol_sec_v1`, the others by `hol_near_grad`, `hol_near_Dstar`,
`hol_near_val`; the moduli of the cut-offs are those of `ζ` up to `m₁a_j` (as in `holder_DF`).

* `cut1_mod`, `cut2_mod`: the moduli of `ζh(· + s)` and `ζ(h(· + s) - h)`;
* `holder_DFD`.
-/
module

public import CoreLean.WalkUnitsSec4

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Cut

variable {n : ℕ} [NeZero n]

/-- The modulus of `ζh(· + s)`: `Z_β + Z_∞m₁a`. -/
lemma cut1_mod (ζ h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 Zβ Zi a β : ℝ} (hm10 : 0 ≤ m1) (hZi : 0 ≤ Zi)
    (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x') (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ a → |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / a) ^ β)
    (s : Site n) (x x' : Site n) (hd : (Blocks.d1 x x' : ℝ) ≤ a) :
    |ζ x * h (x + s) - ζ x' * h (x' + s)| ≤ (Zβ + Zi * m1 * a) * ((Blocks.d1 x x' : ℝ) / a) ^ β := by
  have hdβ : (Blocks.d1 x x' : ℝ) ≤ a * ((Blocks.d1 x x' : ℝ) / a) ^ β :=
    le_mul_rpow_div (Nat.cast_nonneg _) ha hd hβ0 hβ1
  have e : ζ x * h (x + s) - ζ x' * h (x' + s) = (ζ x - ζ x') * h (x + s) + ζ x' * (h (x + s) - h (x' + s)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |ζ x - ζ x'| * |h (x + s)| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / a) ^ β :=
    (mul_le_of_le_one_right (abs_nonneg _) (hh1 _)).trans (hζm x x' hd)
  have h2 : |ζ x'| * |h (x + s) - h (x' + s)| ≤ Zi * (m1 * (a * ((Blocks.d1 x x' : ℝ) / a) ^ β)) := by
    have hl := hhl (x + s) (x' + s)
    rw [d1_add_add] at hl
    exact mul_le_mul (hζb x') (hl.trans (mul_le_mul_of_nonneg_left hdβ hm10)) (abs_nonneg _) hZi
  nlinarith

/-- The modulus of `ζ(h(· + s) - h)`: `Z_βm₁ + 2Z_∞m₁a`. -/
lemma cut2_mod (ζ h : Site n → ℝ) {m1 Zβ Zi a β : ℝ} (hm10 : 0 ≤ m1) (hZi : 0 ≤ Zi) (hZβ : 0 ≤ Zβ)
    (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (s : Site n) (hs1 : ∀ z, |h (z + s) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x') (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ a → |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / a) ^ β)
    (x x' : Site n) (hd : (Blocks.d1 x x' : ℝ) ≤ a) :
    |ζ x * (h (x + s) - h x) - ζ x' * (h (x' + s) - h x')| ≤
      (Zβ * m1 + 2 * Zi * m1 * a) * ((Blocks.d1 x x' : ℝ) / a) ^ β := by
  have hdβ : (Blocks.d1 x x' : ℝ) ≤ a * ((Blocks.d1 x x' : ℝ) / a) ^ β :=
    le_mul_rpow_div (Nat.cast_nonneg _) ha hd hβ0 hβ1
  have e : ζ x * (h (x + s) - h x) - ζ x' * (h (x' + s) - h x') =
      (ζ x - ζ x') * (h (x + s) - h x) + ζ x' * ((h (x + s) - h (x' + s)) - (h x - h x')) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hr : 0 ≤ ((Blocks.d1 x x' : ℝ) / a) ^ β := by positivity
  have h1 : |ζ x - ζ x'| * |h (x + s) - h x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / a) ^ β * m1 :=
    mul_le_mul (hζm x x' hd) (hs1 x) (abs_nonneg _) (by positivity)
  have hl1 := hhl (x + s) (x' + s)
  rw [d1_add_add] at hl1
  have hl2 := hhl x x'
  have h2 : |ζ x'| * |(h (x + s) - h (x' + s)) - (h x - h x')| ≤
      Zi * (2 * m1 * (a * ((Blocks.d1 x x' : ℝ) / a) ^ β)) := by
    refine mul_le_mul (hζb x') ?_ (abs_nonneg _) hZi
    refine (abs_sub _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hdβ hm10
    linarith
  nlinarith

end Cut

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}
/-- **`lem:walk-units`(iii), `‖ζ𝒟F𝒟'λ‖_β`**, in the frame, differences of either kinds. -/
theorem holder_DFD {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ)
    (hmod : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (lam a - lam b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk) (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h (Dd b' (cfgX X) ν lam)) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
            (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
              (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
                (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
                (Lw T α₁ Λ (Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ) + 2 * (2 * Λ)) * KS2 T N δ α₁ β))) *
          Real.exp (-(δ * T.dF y y')) +
        ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
            (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
              (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)))))) *
          Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
            Real.exp (-(δ * T.dF y y')) * (m1 * (2 * Λ)) +
        ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ * m1 + 2 * Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi * m1) *
            (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
              (16 * T.L * Csc T N * (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 1))))) *
          Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
            Real.exp (-(δ * T.dF y y')) * (2 * Λ) +
        ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
          ((Zβ * m1 + 2 * Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi * m1) *
            (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
              (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1))))) *
          Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
            Real.exp (-(δ * T.dF y y')) * (m1 * (2 * Λ)) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hβ1' : β < 1 := by linarith
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y with haj_def
  have haj : 0 < aj := by positivity
  set U := cfgX X
  set s : Site (SequenceAverages.N0 T) := sh b κ
  have hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x' := LipSteps.lip_of_steps h (fun z μ => (hm1 μ z).1)
  set f1 := hmul h lam with hf1
  set mu := hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' U ν lam) with hmu
  have e1 : hmul h (Dd b' U ν lam) = Dd b' U ν f1 - mu := hmul_Dd b' U ν h lam
  set V1 := Gp' T.toDomSeq U W ΩD (Dd b' U ν f1)
  set V2 := Gp' T.toDomSeq U W ΩD mu
  have hFL : FL T U W ΩD h (Dd b' U ν lam) = hmul h (V1 - V2) := by
    rw [FL_apply, e1, map_sub]
  -- the cut-offs
  set ζ1 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * h (x + s)
  set ζ1n : Site (SequenceAverages.N0 T) → ℝ := fun x => -(ζ x * h (x + s))
  set ζ2 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * (h (x + s) - h x)
  set ζ2n : Site (SequenceAverages.N0 T) → ℝ := fun x => -(ζ x * (h (x + s) - h x))
  have hsplit : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b U κ (FL T U W ΩD h (Dd b' U ν lam)) x) =
      (fun (_ : Unit) x => ((((ζ1 x : ℝ) : ℂ) • Dd b U κ V1 x + ((ζ1n x : ℝ) : ℂ) • Dd b U κ V2 x) +
        ((ζ2 x : ℝ) : ℂ) • V1 x) + ((ζ2n x : ℝ) : ℂ) • V2 x) := by
    funext _ x
    rw [hFL, Dd_hmul, Dd_sub]
    simp only [Pi.sub_apply, ζ1, ζ1n, ζ2, ζ2n]
    push_cast
    module
  rw [hsplit]
  -- the hypotheses on the cut-offs
  have hs1 : ∀ z, |h (z + s) - h z| ≤ m1 := fun z => hm1_sh h hm1 b κ z
  have hζ1s : ∀ x, aj ≤ (dinf x y : ℝ) → ζ1 x = 0 := fun x hx => by simp only [ζ1, hζs x hx, zero_mul]
  have hζ1ns : ∀ x, aj ≤ (dinf x y : ℝ) → ζ1n x = 0 := fun x hx => by
    simp only [ζ1n, hζs x hx, zero_mul, neg_zero]
  have hζ2s : ∀ x, aj ≤ (dinf x y : ℝ) → ζ2 x = 0 := fun x hx => by simp only [ζ2, hζs x hx, zero_mul]
  have hζ2ns : ∀ x, aj ≤ (dinf x y : ℝ) → ζ2n x = 0 := fun x hx => by
    simp only [ζ2n, hζs x hx, zero_mul, neg_zero]
  have hζ1b : ∀ x, |ζ1 x| ≤ Zi := fun x => by
    simp only [ζ1]; rw [abs_mul]
    nlinarith [hζb x, hh1 (x + s), abs_nonneg (ζ x), abs_nonneg (h (x + s))]
  have hζ1nb : ∀ x, |ζ1n x| ≤ Zi := fun x => by simp only [ζ1n]; rw [abs_neg]; exact hζ1b x
  have hζ2b : ∀ x, |ζ2 x| ≤ Zi * m1 := fun x => by
    simp only [ζ2]; rw [abs_mul]
    exact mul_le_mul (hζb x) (hs1 x) (abs_nonneg _) hZi
  have hζ2nb : ∀ x, |ζ2n x| ≤ Zi * m1 := fun x => by simp only [ζ2n]; rw [abs_neg]; exact hζ2b x
  have hζ1m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1 x - ζ1 x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd =>
    cut1_mod ζ h hh1 hm10 hZi haj hβ0 hβ1'.le hhl hζb hζm s x x' hd
  have hζ1nm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1n x - ζ1n x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    have e : ζ1n x - ζ1n x' = -(ζ1 x - ζ1 x') := by simp only [ζ1n, ζ1]; ring
    rw [e, abs_neg]; exact hζ1m x x' hd
  have hζ2m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ2 x - ζ2 x'| ≤ (Zβ * m1 + 2 * Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd =>
    cut2_mod ζ h hm10 hZi hZβ haj hβ0 hβ1'.le s hs1 hhl hζb hζm x x' hd
  have hζ2nm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ2n x - ζ2n x'| ≤ (Zβ * m1 + 2 * Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    have e : ζ2n x - ζ2n x' = -(ζ2 x - ζ2 x') := by simp only [ζ2n, ζ2]; ring
    rw [e, abs_neg]; exact hζ2m x x' hd
  -- the sources
  have hf1s : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f1 x' = 0 := fun x' hx' => by
    simp only [f1, hmul, hsupp x' hx', smul_zero]
  have hf1b : ∀ x', hs (f1 x') ≤ Λ := fun x' => (hs_hmul_le h hh1 lam x').trans (hbd x')
  have hf1m := hmul_mod h hh1 hm1 hβ0 hβ1 hbd hmod
  obtain ⟨hmus, hmub⟩ := mu_bounds H h hm1 b' ν hsupp hbd
  have hΛ' : 0 ≤ Λm + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y' * Λ := by positivity
  have hm2 : 0 ≤ m1 * (2 * Λ) := by positivity
  have hZ1 : 0 ≤ Zβ + Zi * m1 * aj := by positivity
  have hZ2 : 0 ≤ Zβ * m1 + 2 * Zi * m1 * aj := by positivity
  have hZi2 : 0 ≤ Zi * m1 := by positivity
  have bA := hol_sec_v1 H hy' hΛ hΛ' hβ0 hβ1' hf1s hf1b hf1m ζ1 hZ1 hZi hζ1s hζ1b hζ1m hjk b κ b' ν
  have bB := hol_near_grad H hy' hβ0 hβ1' ζ1n hZ1 hZi hζ1ns hζ1nb hζ1nm hjk b κ hm2 hmus hmub
  have bC := hol_near_Dstar H hy' hβ0 hβ1' ζ2 hZ2 hZi2 hζ2s hζ2b hζ2m hjk hΛ hf1s hf1b b' ν
  have bD := hol_near_val H hy' hβ0 hβ1' ζ2n hZ2 hZi2 hζ2ns hζ2nb hζ2nm hjk hm2 hmus hmub
  refine (holderNorm_add_le' _ _).trans (add_le_add ((holderNorm_add_le' _ _).trans (add_le_add
    ((holderNorm_add_le' _ _).trans (add_le_add bA bB)) bC)) bD)

end Frame

end WalkLocal
end CoreLean

end
