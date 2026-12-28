module

public import CoreLean.TW12
public import CoreLean.ContourGauge
public import CoreLean.DT3
public import CoreLean.NCPoly
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # `lem:cube-field`: the transports of the pair and the restriction of the bounds of `ζ`

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-field`: "the transports `Ad_{𝐔(b)}` change the operator norm by a
factor of at most `2`". For a pair `𝐔 = e^{ia₀A'}U` on the bonds of `X` with `U` in `G`, each bond changes the norm by
at most `e^{2a₀‖A'‖_∞}` (`bond_norm_le`), and a path of at most `L^n` bonds of `X` by at most
`e^{2a_n‖A'‖_∞} ⩽ e^{1/2} ⩽ 2` when `a_n‖A'‖_∞ ⩽ ¼` (`pair_transport_le`, `pair_transport_two`).
* `pair_transport_le`, `pair_transport_two`, `ZetaBounds.mono`, `two_exp_le_three`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

/-- **The bounds of `ζ` on a subset.** -/
theorem ZetaBounds.mono {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j : ℕ} {c : ℝ}
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (h : ZetaBounds S Y j c ζ) : ZetaBounds S X j c ζ :=
  ⟨fun x hx => h.range x (hXY hx), fun x hx x' hx' => h.lip x (hXY hx) x' (hXY hx'),
    fun μ x x' h1 h2 h3 h4 => h.dlip μ x x' (hXY h1) (hXY h2) (hXY h3) (hXY h4),
    fun μ x h1 h2 => h.dsup μ x (hXY h1) (hXY h2)⟩

/-- `2e^{3/16} ⩽ 3`. -/
theorem two_exp_le_three : 2 * Real.exp (3 / 16) ≤ 3 := by
  have h := RetainedNear.exp_half_le_two' (x := 3 / 4) (by norm_num)
  have e : Real.exp (3 / 16) * Real.exp (3 / 16) = Real.exp (3 / 4 / 2) := by rw [← Real.exp_add]; norm_num
  have hp := Real.exp_pos (3 / 16)
  nlinarith only [h, e, hp]

/-- **The transports of a pair along a path in `X`**: `‖Ad_{𝐔(γ)}Z‖ ⩽ e^{2ε|γ|}‖Z‖` for `a₀‖A'‖ ⩽ ε`. -/
theorem pair_transport_le {G : GaugeGroup N} {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat) (hU : ∀ b, U b ∈ G.carrier)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) {ε : ℝ} (hε : ∀ b, a0 S * ‖A' b‖ ≤ ε) :
    ∀ (γ : List (Bond (SequenceAverages.N0 S))), (∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) →
      ∀ Z : Mat, ‖Ad ((pairConfig S q).hol γ) Z‖ ≤ Real.exp (2 * ε) ^ γ.length * ‖Z‖
  | [], _, Z => by simp [Config.hol, Ad]
  | b :: γ, hγ, Z => by
    have ih := pair_transport_le q U A' hU hrep hε γ (fun b' hb' => hγ b' (List.mem_cons_of_mem _ hb')) Z
    have ha := a0_pos S
    -- the bond `b`
    have hbond : ∀ (κ : Fin 4) (y : Site (SequenceAverages.N0 S)), y ∈ fineSet S X → y + unit _ κ ∈ fineSet S X →
        ‖(((pairConfig S q) κ y : Matˣ) : Mat)‖ ≤ Real.exp ε ∧
          ‖((((pairConfig S q) κ y)⁻¹ : Matˣ) : Mat)‖ ≤ Real.exp ε := fun κ y h1 h2 => by
      have hb : (κ, y) ∈ supportBondSet S (fineSet S X) := ⟨h1, h2⟩
      have e : (pairConfig S q) κ y = expU (Complex.I • (aC S • A' ⟨(κ, y), hb⟩)) * U ⟨(κ, y), hb⟩ := by
        show supportedConfigValue S (fineSet S X) q.1 κ y = _
        unfold supportedConfigValue
        rw [dite_eq_left hb, hrep, mul_smul]
      have hnA : ‖aC S • A' ⟨(κ, y), hb⟩‖ ≤ ε := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]; exact hε _
      obtain ⟨k1, k2⟩ := bond_norm_le (G.unitary _ (hU ⟨(κ, y), hb⟩)) (aC S • A' ⟨(κ, y), hb⟩)
      rw [e]
      exact ⟨k1.trans (Real.exp_le_exp.2 hnA), k2.trans (Real.exp_le_exp.2 hnA)⟩
    have hval : ‖((((pairConfig S q).val b) : Matˣ) : Mat)‖ ≤ Real.exp ε ∧
        ‖(((((pairConfig S q).val b)⁻¹) : Matˣ) : Mat)‖ ≤ Real.exp ε := by
      obtain ⟨hs, hp⟩ := hγ b List.mem_cons_self
      obtain ⟨y, κ, s⟩ := b
      cases s
      · have hpl : Bond.plus ⟨y, κ, false⟩ = y - unit _ κ := by simp [Bond.plus]
        rw [hpl] at hp
        have hy : y - unit _ κ + unit _ κ = y := sub_add_cancel _ _
        have hv : (pairConfig S q).val ⟨y, κ, false⟩ = ((pairConfig S q) κ (y - unit _ κ))⁻¹ := by
          simp [Config.val]
        obtain ⟨k1, k2⟩ := hbond κ (y - unit _ κ) hp (by rw [hy]; exact hs)
        rw [hv, inv_inv]
        exact ⟨k2, k1⟩
      · have hpl : Bond.plus ⟨y, κ, true⟩ = y + unit _ κ := by simp [Bond.plus]
        rw [hpl] at hp
        have hv : (pairConfig S q).val ⟨y, κ, true⟩ = (pairConfig S q) κ y := by simp [Config.val]
        rw [hv]
        exact hbond κ y hs hp
    rw [Transports.hol_cons, Ad_mul, List.length_cons, pow_succ]
    set W := (pairConfig S q).val b
    set Y := Ad ((pairConfig S q).hol γ) Z
    have hAd : ‖Ad W Y‖ ≤ ‖((W : Matˣ) : Mat)‖ * ‖Y‖ * ‖(((W⁻¹ : Matˣ)) : Mat)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hexp : Real.exp (2 * ε) = Real.exp ε * Real.exp ε := by rw [← Real.exp_add]; ring_nf
    have hY0 := norm_nonneg Y
    have hW0 := norm_nonneg ((W : Matˣ) : Mat)
    have hpow : 0 ≤ Real.exp (2 * ε) ^ γ.length := pow_nonneg (Real.exp_pos _).le _
    calc ‖Ad W Y‖ ≤ ‖((W : Matˣ) : Mat)‖ * ‖Y‖ * ‖(((W⁻¹ : Matˣ)) : Mat)‖ := hAd
      _ ≤ Real.exp ε * (Real.exp (2 * ε) ^ γ.length * ‖Z‖) * Real.exp ε := by
          gcongr
          · exact hval.1
          · exact hval.2
      _ = Real.exp (2 * ε) ^ γ.length * Real.exp (2 * ε) * ‖Z‖ := by rw [hexp]; ring

/-- **The transports of a pair along a path of at most `L^n` bonds of `X` change the norm by at most `2`**, for
`a_n‖A'‖ ⩽ ¼`. -/
theorem pair_transport_two {G : GaugeGroup N} {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat) (hU : ∀ b, U b ∈ G.carrier)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) {n : ℕ}
    (hA : ∀ b, sp S.L S.k n * ‖A' b‖ ≤ 1 / 4) (x : Site (SequenceAverages.N0 S))
    (γ : List (Bond (SequenceAverages.N0 S))) (_ : Transports.IsPath x γ)
    (hγ : ∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) (hlen : γ.length ≤ S.L ^ n) (Z : Mat) :
    ‖Ad ((pairConfig S q).hol γ) Z‖ ≤ 2 * ‖Z‖ := by
  have ha := a0_pos S
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  set ε := 1 / (4 * (S.L : ℝ) ^ n) with hεdef
  have hε : ∀ b, a0 S * ‖A' b‖ ≤ ε := fun b => by
    rw [hεdef, le_div_iff₀ (by positivity)]
    have h := hA b
    have e : sp S.L S.k n = (S.L : ℝ) ^ n * a0 S := WalkFamilies.sp_eq_a0 n
    rw [e] at h
    nlinarith only [h]
  refine (pair_transport_le q U A' hU hrep hε γ hγ Z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.exp_nat_mul]
  have hlr : (γ.length : ℝ) ≤ (S.L : ℝ) ^ n := by exact_mod_cast hlen
  have : (γ.length : ℝ) * (2 * ε) ≤ 1 / 2 := by
    rw [hεdef]
    rw [show (γ.length : ℝ) * (2 * (1 / (4 * (S.L : ℝ) ^ n))) = (γ.length : ℝ) / (S.L : ℝ) ^ n / 2 by
      field_simp; ring]
    have := (div_le_one hLn).2 hlr
    linarith only [this]
  exact (Real.exp_le_exp.2 this).trans CoreLean.RelativeAverage.exp_half_le_two

end RetainedSmallField
end CoreLean

end
