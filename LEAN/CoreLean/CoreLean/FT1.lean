module

public import CoreLean.SS4e
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # `prop:far-terms`, FT1: the five quantities of `eq:shift-domain` are seminorms

Proof of `prop:far-terms`: "For `|t_□| ≤ r` the field `𝐀₀ + t_□δ𝐀` with the function `ψ'₀ + t_□δψ'` satisfies
`eq:shift-domain` with `ρ = ⅔α₂`, the five quantities being seminorms of the field and of the function." The suprema
`supOn` and the Hölder numbers `holderNormOn` are subadditive (`supOn_add_le`, `holderNormOn_add_le`) and homogeneous
under complex scalars (`supOn_smul_le`, `holderNormOn_smul_le`: `Ad` is linear); the gradient `∇_UA` is linear in `A`
(`gradU_add_smul`). So `Q(𝐀₀ + tδ𝐀) ≤ Q(𝐀₀) + |t|Q(δ𝐀)` for each of the five quantities, and
`Q(δ𝐀) ≤ r⁻¹Q(rδ𝐀)` (`shift_domain_line`): if `𝐀₀, ψ'₀` and `rδ𝐀, rδψ'` satisfy `eq:shift-domain` with `ρ₀` and `ρ₁`,
then `𝐀₀ + tδ𝐀, ψ'₀ + tδψ'` satisfy it with `ρ₀ + |t|ρ₁/r`.
* `supOn_smul_le`, `holderNormOn_smul_le`, `gradU_add_smul`, `shift_domain_line`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
theorem supOn_smul_le {α : Type*} [Finite α] {P : α → Prop} (t : ℂ) (f : α → Mat) :
    supOn P (fun a => ‖t • f a‖) ≤ ‖t‖ * supOn P (fun a => ‖f a‖) :=
  (supOn_le_iff (mul_nonneg (norm_nonneg _) (supOn_nonneg fun _ => norm_nonneg _))).2 fun a ha => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (le_supOn (f := fun a => ‖f a‖) ha) (norm_nonneg _)

omit [NeZero N] in
theorem holderNormOn_smul_le {n : ℕ} [NeZero n] {ι : Type*} [Finite ι] {L j : ℕ} {U : Config N n} {β : ℝ}
    {f : ι → Site n → Mat} {P : ι → Site n → Site n → Prop} (t : ℂ) :
    holderNormOn L j U β (fun i y => t • f i y) P ≤ ‖t‖ * holderNormOn L j U β f P := by
  refine (holderNormOn_le_iff (mul_nonneg (norm_nonneg _) holderNormOn_nonneg)).2
    fun i x x' γ hP hne hd hγ => ?_
  have hle : ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖ ≤
      holderNormOn L j U β f P := (holderNormOn_le_iff holderNormOn_nonneg).1 le_rfl i x x' γ hP hne hd hγ
  have e : Ad (U.hol γ) (t • f i x') - t • f i x = t • (Ad (U.hol γ) (f i x') - f i x) := by
    rw [Ad_smul, smul_sub]
  rw [e, norm_smul]
  have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) := by positivity
  calc ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * (‖t‖ * ‖Ad (U.hol γ) (f i x') - f i x‖)
      = ‖t‖ * (((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖) := by ring
    _ ≤ ‖t‖ * holderNormOn L j U β f P := mul_le_mul_of_nonneg_left hle (norm_nonneg _)

omit [NeZero N] in
theorem gradU_add_smul {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (A B : Form1 N n) (t : ℂ) (q : Fin 4 × Fin 4)
    (y : Site n) : Transports.gradU a U (A + t • B) q y = Transports.gradU a U A q y + t • Transports.gradU a U B q y := by
  show a⁻¹ • (Ad (U q.1 y) ((A + t • B) q.2 (y + unit n q.1)) - (A + t • B) q.2 y) =
    a⁻¹ • (Ad (U q.1 y) (A q.2 (y + unit n q.1)) - A q.2 y) + t • (a⁻¹ • (Ad (U q.1 y) (B q.2 (y + unit n q.1)) -
      B q.2 y))
  simp only [Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]
  rw [smul_comm t a⁻¹, ← smul_add]
  congr 1
  rw [smul_sub]
  abel


omit [NeZero N] in
theorem gradU_smul {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (B : Form1 N n) (t : ℂ) (q : Fin 4 × Fin 4)
    (y : Site n) : Transports.gradU a U (t • B) q y = t • Transports.gradU a U B q y := by
  show a⁻¹ • (Ad (U q.1 y) ((t • B) q.2 (y + unit n q.1)) - (t • B) q.2 y) =
    t • (a⁻¹ • (Ad (U q.1 y) (B q.2 (y + unit n q.1)) - B q.2 y))
  simp only [Pi.smul_apply, Ad_smul]
  rw [smul_comm t a⁻¹, ← smul_sub]

omit [NeZero N] in
/-- `sup ‖F + tG‖ ≤ sup ‖F‖ + |t| sup ‖G‖` and `sup ‖G‖ ≤ r⁻¹ sup ‖rG‖`. -/
theorem supOn_line {α : Type*} [Finite α] {P : α → Prop} (F G : α → Mat) (t : ℂ) {r : ℝ} (hr : 0 < r) :
    supOn P (fun a => ‖F a + t • G a‖) ≤ supOn P (fun a => ‖F a‖) + ‖t‖ * supOn P (fun a => ‖G a‖) ∧
      supOn P (fun a => ‖G a‖) ≤ r⁻¹ * supOn P (fun a => ‖((r : ℝ) : ℂ) • G a‖) := by
  have a1 := supOn_add_le (P := P) F (fun a => t • G a)
  have a2 := supOn_smul_le (P := P) t G
  refine ⟨by linarith only [a1, a2], ?_⟩
  have e : (fun a => ‖G a‖) = fun a => ‖(((r : ℝ) : ℂ))⁻¹ • (((r : ℝ) : ℂ) • G a)‖ := by
    funext a; rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr.ne'), one_smul]
  rw [e]
  refine (supOn_smul_le _ _).trans_eq ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- The same for the Hölder numbers. -/
theorem holderNormOn_line {n : ℕ} [NeZero n] {ι : Type*} [Finite ι] {L j : ℕ} {U : Config N n} {β : ℝ}
    {P : ι → Site n → Site n → Prop} (F G : ι → Site n → Mat) (t : ℂ) {r : ℝ} (hr : 0 < r) :
    holderNormOn L j U β (fun i y => F i y + t • G i y) P ≤
        holderNormOn L j U β F P + ‖t‖ * holderNormOn L j U β G P ∧
      holderNormOn L j U β G P ≤ r⁻¹ * holderNormOn L j U β (fun i y => ((r : ℝ) : ℂ) • G i y) P := by
  have a1 := holderNormOn_add_le (L := L) (j := j) (U := U) (β := β) (f := F) (g := fun i y => t • G i y) (P := P)
  have a2 := holderNormOn_smul_le (L := L) (j := j) (U := U) (β := β) (f := G) (P := P) t
  refine ⟨by linarith only [a1, a2], ?_⟩
  have e : G = fun i y => (((r : ℝ) : ℂ))⁻¹ • (((r : ℝ) : ℂ) • G i y) := by
    funext i y; rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr.ne'), one_smul]
  conv_lhs => rw [e]
  refine (holderNormOn_smul_le (f := fun i y => ((r : ℝ) : ℂ) • G i y) _).trans_eq ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]

variable (S : SeqDom)

/-- **The domain `eq:shift-domain` along a line** (see the module documentation). -/
theorem shift_domain_line {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (A₀ δA : Form1 N (SequenceAverages.N0 S)) (ψ₀ δψ : Form0 N (SequenceAverages.N0 S)) {r ρ₀ ρ₁ : ℝ} (hr : 0 < r)
    (h1 : sp S.L S.k j * sup1On S X A₀ ≤ ρ₀) (h2 : sp S.L S.k j ^ 2 * supGradOn S X U A₀ ≤ ρ₀)
    (h3 : sp S.L S.k j ^ 2 * holderGradOn S X j U β A₀ ≤ ρ₀) (h4 : sp S.L S.k j ^ 2 * sup0On S X ψ₀ ≤ ρ₀)
    (h5 : sp S.L S.k j ^ 2 * holder0On S X j U β ψ₀ ≤ ρ₀)
    (k1 : sp S.L S.k j * sup1On S X (((r : ℝ) : ℂ) • δA) ≤ ρ₁)
    (k2 : sp S.L S.k j ^ 2 * supGradOn S X U (((r : ℝ) : ℂ) • δA) ≤ ρ₁)
    (k3 : sp S.L S.k j ^ 2 * holderGradOn S X j U β (((r : ℝ) : ℂ) • δA) ≤ ρ₁)
    (k4 : sp S.L S.k j ^ 2 * sup0On S X (((r : ℝ) : ℂ) • δψ) ≤ ρ₁)
    (k5 : sp S.L S.k j ^ 2 * holder0On S X j U β (((r : ℝ) : ℂ) • δψ) ≤ ρ₁) (t : ℂ) :
    sp S.L S.k j * sup1On S X (A₀ + t • δA) ≤ ρ₀ + ‖t‖ * ρ₁ / r ∧
      sp S.L S.k j ^ 2 * supGradOn S X U (A₀ + t • δA) ≤ ρ₀ + ‖t‖ * ρ₁ / r ∧
      sp S.L S.k j ^ 2 * holderGradOn S X j U β (A₀ + t • δA) ≤ ρ₀ + ‖t‖ * ρ₁ / r ∧
      sp S.L S.k j ^ 2 * sup0On S X (ψ₀ + t • δψ) ≤ ρ₀ + ‖t‖ * ρ₁ / r ∧
      sp S.L S.k j ^ 2 * holder0On S X j U β (ψ₀ + t • δψ) ≤ ρ₀ + ‖t‖ * ρ₁ / r := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have ht := norm_nonneg t
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  -- `s·Q(F + tG) ≤ s·Q(F) + |t|r⁻¹·s·Q(rG)` gives the bound
  have key : ∀ {s q0 qd qr : ℝ}, 0 ≤ s → qd ≤ r⁻¹ * qr → s * q0 ≤ ρ₀ →
      s * qr ≤ ρ₁ → ∀ {qs : ℝ}, qs ≤ q0 + ‖t‖ * qd → s * qs ≤ ρ₀ + ‖t‖ * ρ₁ / r := by
    intro s q0 qd qr hs hd h0 hr1 qs hqs
    have a1 := mul_le_mul_of_nonneg_left hqs hs
    have a2 : s * (‖t‖ * qd) ≤ ‖t‖ * (r⁻¹ * (s * qr)) := by
      have := mul_le_mul_of_nonneg_left hd hs
      have e : s * (‖t‖ * qd) = ‖t‖ * (s * qd) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ ht
      calc s * qd ≤ s * (r⁻¹ * qr) := this
        _ = r⁻¹ * (s * qr) := by ring
    have a3 : ‖t‖ * (r⁻¹ * (s * qr)) ≤ ‖t‖ * (r⁻¹ * ρ₁) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 hri.le) ht
    have e2 : ‖t‖ * (r⁻¹ * ρ₁) = ‖t‖ * ρ₁ / r := by field_simp
    have e3 : s * (q0 + ‖t‖ * qd) = s * q0 + s * (‖t‖ * qd) := by ring
    linarith only [a1, a2, a3, e2, e3, h0]
  have hs1 : (0 : ℝ) ≤ sp S.L S.k j := hsj.le
  have hs2 : (0 : ℝ) ≤ sp S.L S.k j ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l1, l2⟩ := supOn_line (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S X) q.1) (fun q => A₀ q.1 q.2) (fun q => δA q.1 q.2) t hr
    exact key hs1 l2 h1 k1 l1
  · obtain ⟨l1, l2⟩ := supOn_line (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      PlaqIn (fineSet S X) q.1 q.2.1 q.2.2) (fun q => Transports.gradU (aC S) U A₀ (q.1, q.2.1) q.2.2)
      (fun q => Transports.gradU (aC S) U δA (q.1, q.2.1) q.2.2) t hr
    have f1 : supGradOn S X U (A₀ + t • δA) = supOn
        (fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
        (fun q => ‖Transports.gradU (aC S) U A₀ (q.1, q.2.1) q.2.2 +
          t • Transports.gradU (aC S) U δA (q.1, q.2.1) q.2.2‖) := by
      unfold supGradOn; simp only [gradU_add_smul]
    have f2 : supGradOn S X U (((r : ℝ) : ℂ) • δA) = supOn
        (fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
        (fun q => ‖((r : ℝ) : ℂ) • Transports.gradU (aC S) U δA (q.1, q.2.1) q.2.2‖) := by
      unfold supGradOn; simp only [gradU_smul]
    rw [f1]
    rw [f2] at k2
    exact key hs2 l2 h2 k2 l1
  · have e : ∀ C : Form1 N (SequenceAverages.N0 S), holderGradOn S X j U β C =
        holderNormOn S.L j U β (Transports.gradU (aC S) U C)
          (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) := fun C => rfl
    obtain ⟨l1, l2⟩ := holderNormOn_line (ι := Fin 4 × Fin 4) (L := S.L) (j := j) (U := U) (β := β)
      (P := fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
      (Transports.gradU (aC S) U A₀) (Transports.gradU (aC S) U δA) t hr
    have f1 : Transports.gradU (aC S) U (A₀ + t • δA) =
        fun q y => Transports.gradU (aC S) U A₀ q y + t • Transports.gradU (aC S) U δA q y :=
      funext fun q => funext fun y => gradU_add_smul _ _ _ _ _ _ _
    have f2 : Transports.gradU (aC S) U (((r : ℝ) : ℂ) • δA) =
        fun q y => ((r : ℝ) : ℂ) • Transports.gradU (aC S) U δA q y :=
      funext fun q => funext fun y => gradU_smul _ _ _ _ _ _
    rw [e, f1]
    rw [e, f2] at k3
    rw [e] at h3
    exact key hs2 l2 h3 k3 l1
  · obtain ⟨l1, l2⟩ := supOn_line (P := fun x : Site (SequenceAverages.N0 S) => x ∈ fineSet S X) ψ₀ δψ t hr
    exact key hs2 l2 h4 k4 l1
  · obtain ⟨l1, l2⟩ := holderNormOn_line (ι := Unit) (L := S.L) (j := j) (U := U) (β := β)
      (P := fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) (fun _ : Unit => ψ₀)
      (fun _ : Unit => δψ) t hr
    exact key hs2 l2 h5 k5 l1

end RetainedSmallField
end CoreLean

end
