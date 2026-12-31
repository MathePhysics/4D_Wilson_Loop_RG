module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.BoxFrameField

/-!
# The forms on the two cells of a bond

Core, `lem:link-product` and `prop:third-configuration`.
The same logarithm gives both the form for the explicit conditions
and the value bound used to estimate the distance of the averages.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo LatticePaths Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {i : ℕ} {r : ℝ}

/-- A field over the two cells in `def:chain-pair`, in the gauge `q`.
Only the values of the form and the two endpoint factors are bounded. -/
def IsBaseStepChart (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i))
    (U : GField G S.size) (q : Site S.size → G.carrier) (W : Config N S.size) (t : ℝ) : Prop :=
  ∃ (F : Form1 N S.size) (k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    EqOnBondsIn (S.bondCells hi b) W ((expMul (S.spacing 0 : ℂ) F U.toConfig).gauge k) ∧
    (∀ d ∈ bondsIn (S.bondCells hi b), F d.1 d.2 ∈ G.lieC ∧ S.spacing i * ‖F d.1 d.2‖ ≤ t) ∧
    ∀ y, y = b.2 ∨ y = b.2 + unit _ b.1 →
      let x := (S.cells i hi).centre y
      ∃ l ∈ G.lieC, ‖l‖ ≤ t ∧ k x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)


variable {U : GField G S.size} {A B H : Form1 N S.size} {X : Finset (Site S.size)}
  {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : Config N S.size}
  {t s a : ℝ}

/-- The canonical product in `lem:link-product` from the values alone. -/
theorem baseStepProduct (hG : G.LieInput) (ha : S.spacing 0 ≤ a)
    (hW : EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) B U.toConfig))
    (hB : ∀ d ∈ bondsIn X, B d.1 d.2 ∈ G.lieC ∧ a * ‖B d.1 d.2‖ ≤ t)
    (hA : ∀ d ∈ bondsIn X, A d.1 d.2 ∈ G.lieC ∧ a * ‖A d.1 d.2‖ ≤ s)
    (ht : t ≤ 1 / 256) (hs : s ≤ 1 / 256) :
    let F := movedForm (S.spacing 0) A B
    EqOnBondsIn X (expMul (S.spacing 0 : ℂ) A W) (expMul (S.spacing 0 : ℂ) F U.toConfig) ∧
      ∀ d ∈ bondsIn X, F d.1 d.2 ∈ G.lieC ∧ a * ‖F d.1 d.2‖ ≤ 2 * (s + t) := by
  have small {M : Matrix (Fin N) (Fin N) ℂ} {p : ℝ} (hm : a * ‖M‖ ≤ p) (hp : p ≤ 1 / 256) :
      S.spacing 0 * ‖M‖ < 1 / 4 :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      ((hm.trans hp).trans_lt (by norm_num))
  intro F
  constructor
  · intro d hd
    rw [expMul, hW d hd, expMul, expMul, ← mul_assoc,
      ← expU_movedForm (small (hA d hd).2 hs) (small (hB d hd).2 ht)]
  · intro d hd
    obtain ⟨h₁, h₂⟩ := hA d hd
    obtain ⟨h₃, h₄⟩ := hB d hd
    let V := G.lieCSubmodule hG
    refine ⟨V.smul_mem _ (psi_mem_lieC hG (V.smul_mem _ h₁) (V.smul_mem _ h₃) ?_ ?_),
      mul_norm_movedForm_le ha h₂ h₄ hs ht⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
      exact small h₂ hs
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
      exact small h₄ ht

/-- The outer bonds of `def:chain-pair`. The last factor of the gauge
is the transformation of the gauged move. -/
theorem isBaseStepChart_gaugedMove {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    {q : Site S.size → G.carrier} (hG : G.LieInput)
    (heq : EqOnBondsIn (S.bondCells hi b) W ((expMul (S.spacing 0 : ℂ) B U.toConfig).gauge k))
    (hB : ∀ d ∈ bondsIn (S.bondCells hi b),
      B d.1 d.2 ∈ G.lieC ∧ S.spacing i * ‖B d.1 d.2‖ ≤ s)
    (hH : ∀ d ∈ bondsIn (S.bondCells hi b),
      Ad (k d.2)⁻¹ (H d.1 d.2) ∈ G.lieC ∧ S.spacing i * ‖Ad (k d.2)⁻¹ (H d.1 d.2)‖ ≤ t)
    (hs : s ≤ 1 / 256) (ht : t ≤ 1 / 256)
    (hg : ∀ y, y = b.2 ∨ y = b.2 + unit _ b.1 →
      let x := (S.cells i hi).centre y
      (∃ l ∈ G.lieC, ‖l‖ ≤ s ∧ k x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) ∧
      ∃ l ∈ G.lieC, ‖l‖ ≤ t ∧ D.moveGauge H W x = expU (Complex.I • l)) :
    IsBaseStepChart hi b U q (D.gaugedMove H W) (2 * (t + s)) := by
  let P := AdF1 (fun x ↦ (k x)⁻¹) H
  let V := expMul (S.spacing 0 : ℂ) B U.toConfig
  have h := baseStepProduct (A := P) hG (S.spacing_monotone (Nat.zero_le i))
    (W := V) (fun _ _ ↦ rfl) hB hH hs ht
  refine ⟨movedForm (S.spacing 0) P B, D.moveGauge H W * k, ?_, h.2, ?_⟩
  · rw [D.gaugedMove_eq_gauge, ← Config.gauge_gauge]
    intro d hd
    have eq : moveC W ((S.spacing 0 : ℂ) • H) d.1 d.2 =
        (expMul (S.spacing 0 : ℂ) P V).gauge k d.1 d.2 := by
      rw [moveC, heq d hd, Config.gauge, Config.gauge]
      simp only [V, expMul, P, AdF1, Pi.smul_apply, smul_smul, ← Ad_smul, ← expU_conj, inv_inv]
      group
    rw [Config.gauge, eq, Config.gauge, Config.gauge, Config.gauge, h.1 d hd]
  · intro y hy
    obtain ⟨⟨p, hp, hps, ep⟩, l, hl, hlt, el⟩ := hg y hy
    have hu := hlt.trans_lt (ht.trans_lt (by norm_num : (1 : ℝ) / 256 < 1 / 4))
    have hv := hps.trans_lt (hs.trans_lt (by norm_num : (1 : ℝ) / 256 < 1 / 4))
    refine ⟨psi l p, psi_mem_lieC hG hl hp hu hv,
      (norm_psi_le_mul (by linarith only [ht, hs, hlt, hps])).trans
        (by linarith only [hlt, hps, norm_nonneg l, norm_nonneg p]), ?_⟩
    have e := expU_inv_smul_psi (X := l) (Y := p) one_pos (by simpa using hu)
      (by simpa using hv)
    simp only [Complex.ofReal_one, mul_one, inv_one, one_smul] at e
    rw [Pi.mul_apply, ep, el, e, mul_assoc]

end CoreLean.WilsonLoop

end
