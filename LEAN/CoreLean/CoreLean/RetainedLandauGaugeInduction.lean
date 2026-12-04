import CoreLean.RetainedLandauGaugeInitialScale
import CoreLean.RetainedLandauGaugeRegularity
import CoreLean.RetainedLandauGaugeFirstOrder

/-! The induction joining the correction, constraint and a priori bounds. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
open Blocks SFBounds WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- Enlarge the common coefficient of the four regional estimates. -/
theorem RegionalGaugeBounds.mono {U : Cfg} {A : Forms} {M M' : ℝ}
    (h : RegionalGaugeBounds S U A M) (hM : M ≤ M') : RegionalGaugeBounds S U A M' := by
  intro j hj μ x hx
  obtain ⟨hA, hD, hDD, hLap⟩ := h j hj μ x hx
  exact ⟨hA.trans hM, fun ν => (hD ν).trans hM, hDD.trans hM, hLap.trans hM⟩

/-- Increase the right-hand side of the regional bounds for a representative. -/
theorem RetainedLandauGaugeAt.mono {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ U : Cfg} {ε B ε' B' : ℝ}
    (h : RetainedLandauGaugeAt S hG ΩD U₀ U ε B)
    (hSize : B * ε ≤ B' * ε') : RetainedLandauGaugeAt S hG ΩD U₀ U ε' B' := by
  obtain ⟨u, A, hU, hAdm, hA, hMove, hGauge, hReg, hData⟩ := h
  exact ⟨u, A, hU, hAdm, hA, hMove, hGauge, hReg.mono hSize, hData⟩

/-- The data equation needed when improving the corrected field's bound. -/
def LandauInductionConstraint (S : SeqDom) (G : GaugeGroup N)
    (U₀ U : Config N (SequenceAverages.N0 S)) (α₁ α₂ : ℝ) : Prop :=
  ∀ (u : Site (SequenceAverages.N0 S) → GLN) (A : Form1 N (SequenceAverages.N0 S)),
    (∀ x, u x ∈ G.carrier) → (∀ μ x, A μ x ∈ G.lie) → Admissible S .mean U₀ u →
    U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC S • A) →
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
    relativeAverage S U₀ A = constraintField S .mean (layerData S U) (layerData S U₀) ∧
      ∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ 480 * S.L * α₁

set_option maxHeartbeats 1500000 in
-- Apply the correction on the next prefix and recover the same a priori coefficient.
/-- The successor step with the data equation at the new prefix. -/
theorem retained_landau_induction_successor {G : GaugeGroup N} (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ U : Cfg)
    {m : ℕ} (hm : m ≤ S.k) {α₀ α₁ αPrev cₐ Cₐ B₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ : 0 ≤ B₂ * (α₀ + αPrev)) (hC : 0 ≤ Cₐ)
    (hβSmall : B₂ * (α₀ + αPrev) ≤ cₐ) (hα₁Small : α₁ ≤ cₐ)
    (hStepSmall : Cₐ * (B₂ * (α₀ + αPrev)) ≤ cₐ)
    (hQuadratic : Cₐ * (α₀ + Cₐ * (B₂ * (α₀ + αPrev))) *
      (Cₐ * (B₂ * (α₀ + αPrev))) ≤ α₀ + α₁)
    (hPrev : RetainedLandauGaugeAt (S.truncate (m - 1)) hG ΩD U₀ U (α₀ + αPrev) B₂)
    (hCorrection : RetainedLandauCorrectionAt S hG ΩD U₀ m cₐ Cₐ)
    (hApriori : RetainedLandauAprioriAt (S.truncate m) hG ΩD U₀ α₀ cₐ Cₐ B₂)
    (hReg : RegularField (S.truncate m) hG U α₀)
    (hAxial : InAxialGauge (S.truncate m) .mean U₀ U)
    (hConstraint : LandauInductionConstraint (S.truncate m) G U₀ U α₁
      (Cₐ * (B₂ * (α₀ + αPrev)))) :
    RetainedLandauGaugeAt (S.truncate m) hG ΩD U₀ U (α₀ + α₁) B₂ := by
  let T := S.truncate m
  let T₁ := S.truncate (m - 1)
  let β := B₂ * (α₀ + αPrev)
  let α₂ := Cₐ * β
  obtain ⟨u₁, A₁, hU₁, hAdm₁, hA₁, hMove₁, hGauge₁, hReg₁, hData₁⟩ := hPrev
  have hAct₁ : U.gauge (fun x => (u₁ x)⁻¹) = AverageHolo.moveC U₀ (aC S • A₁) := hMove₁
  have hRestore : (AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁ = U := by
    rw [← hAct₁]
    simpa only [inv_inv] using RelativeAverage.gauge_gauge_inv U (fun x => (u₁ x)⁻¹)
  have hInput (j : ℕ) (hj : j ≤ m) (μ : Fin 4) (x : Fine) (hx : S.ef x ∈ S.Ω j) :
      let a := sp S.L S.k (min j (m - 1))
      a * ‖A₁ μ x‖ ≤ β ∧ ∀ ν : Fin 4, a ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ β := by
    let ℓ := min j (m - 1)
    have hℓ : ℓ ≤ S.k := (min_le_left _ _).trans (hj.trans hm)
    have hx₁ : T₁.ef x ∈ T₁.Ω ℓ := by
      rw [show T₁.Ω ℓ = S.Ω ℓ from truncate_Ω_of_le S (min_le_right _ _)]
      exact S.Ω_anti (min_le_left _ _) hx
    exact ⟨(hReg₁ ℓ hℓ μ x hx₁).1, (hReg₁ ℓ hℓ μ x hx₁).2.1⟩
  have hAx : InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) := by
    rwa [hRestore]
  obtain ⟨lam, A, hLam, hA, hAdm, hChange, hGauge, hL, hDL, hAVal⟩ :=
    hCorrection A₁ u₁ β hβ hβSmall hA₁ hU₁ hInput hAdm₁ hAx
  let u' (x : Fine) : GLN := expU (Complex.I • lam x)
  let u (x : Fine) : GLN := u₁ x * u' x
  have hU (x : Fine) : u x ∈ G.carrier := by
    refine G.carrier.mul_mem (hU₁ x) ?_
    simpa only [Complex.ofReal_one, mul_one] using (hLam x).2 1
  have hMove : U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC S • A) := by
    have hComp : U.gauge (fun x => (u x)⁻¹) =
        (U.gauge (fun x => (u₁ x)⁻¹)).gauge (fun x => (u' x)⁻¹) := by
      funext μ x
      simp only [Config.gauge, u, _root_.mul_inv_rev, inv_inv]
      group
    rw [hComp, hAct₁]
    exact hChange
  have hVal (j : ℕ) (hj : j ≤ T.k) (μ : Fin 4) (x : Fine) (hx : T.ef x ∈ T.Ω j) :
      sp T.L T.k j * ‖A μ x‖ ≤ α₂ :=
    (mul_le_mul_of_nonneg_right (regional_spacing_le hj hx) (norm_nonneg _)).trans (hAVal μ x)
  obtain ⟨hEq, hAverage⟩ := hConstraint u A hU hA hAdm hMove hVal
  have hMoved : RegularField T hG (AverageHolo.moveC U₀ (aC S • A)) α₀ := by
    have hRegU := hReg.gauge hComplex (fun x => (u x)⁻¹) (fun x => G.carrier.inv_mem (hU x))
    exact hMove ▸ hRegU
  refine ⟨u, A, hU, hAdm, hA, hMove, hGauge, ?_, hEq⟩
  exact hApriori A α₁ α₂ hα₁ (mul_nonneg hC hβ) hα₁Small hStepSmall hA
    hMoved hGauge hVal hAverage hQuadratic

private theorem retainedLandauGaugeAt_congr {G : GaugeGroup N} (hG : G.LieInput)
    {S T : SeqDom} (hST : S = T)
    {D : Set (Tor (ellT S.L S.mT))} {D' : Set (Tor (ellT T.L T.mT))}
    {V₀ V : Config N (SequenceAverages.N0 S)} {V₀' V' : Config N (SequenceAverages.N0 T)}
    (hD : HEq D D') (h₀ : HEq V₀ V₀') (h : HEq V V') (a B : ℝ)
    (hAt : RetainedLandauGaugeAt S hG D V₀ V a B) : RetainedLandauGaugeAt T hG D' V₀' V' a B := by
  cases hST
  cases hD
  cases h₀
  cases h
  exact hAt

set_option maxHeartbeats 1200000 in
/-- Induction over the active layers. The bound at the full sequence uses the
data size at the last prefix. -/
theorem retained_landau_induction_from_prefixes {G : GaugeGroup N} (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ U : Cfg)
    (α₀ cₐ Cₐ B₂ : ℝ) (α : ℕ → ℝ) (hC : 0 ≤ Cₐ)
    (hBase : RetainedLandauGaugeAt (S.truncate 0) hG ΩD U₀ U (α₀ + α 0) B₂)
    (hPrefix : ∀ m ≤ S.k, RegularField (S.truncate m) hG U α₀ ∧
      InAxialGauge (S.truncate m) .mean U₀ U)
    (hApriori : ∀ m ≤ S.k, RetainedLandauAprioriAt (S.truncate m) hG ΩD U₀ α₀ cₐ Cₐ B₂)
    (hCorrection : ∀ m ≤ S.k, 0 < m → RetainedLandauCorrectionAt S hG ΩD U₀ m cₐ Cₐ)
    (hConstraint : ∀ m ≤ S.k, LandauInductionConstraint (S.truncate m) G U₀ U (α m)
      (Cₐ * (B₂ * (α₀ + α (m - 1)))))
    (hSize : ∀ m ≤ S.k, let β := B₂ * (α₀ + α (m - 1))
      0 ≤ α m ∧ 0 ≤ β ∧ β ≤ cₐ ∧ α m ≤ cₐ ∧ Cₐ * β ≤ cₐ ∧
        Cₐ * (α₀ + Cₐ * β) * (Cₐ * β) ≤ α₀ + α m) :
    RetainedLandauGaugeAt S hG ΩD U₀ U (α₀ + α S.k) B₂ := by
  have hAll (m : ℕ) : m ≤ S.k →
      RetainedLandauGaugeAt (S.truncate m) hG ΩD U₀ U (α₀ + α m) B₂ := by
    induction m with
    | zero => intro _; exact hBase
    | succ m ih =>
      intro hm
      obtain ⟨hα, hβ, hβSmall, hαSmall, hStepSmall, hQuadratic⟩ := hSize (m + 1) hm
      obtain ⟨hReg, hAx⟩ := hPrefix (m + 1) hm
      have hPrev := ih ((Nat.le_succ m).trans hm)
      exact retained_landau_induction_successor hG hComplex ΩD U₀ U hm hα hβ hC
        hβSmall hαSmall hStepSmall hQuadratic hPrev (hCorrection (m + 1) hm (Nat.succ_pos m))
        (hApriori (m + 1) hm) hReg hAx (hConstraint (m + 1) hm)
  exact retainedLandauGaugeAt_congr hG (truncate_full S)
    (D := ΩD) (D' := ΩD) (V₀ := U₀) (V₀' := U₀) (V := U) (V' := U)
    HEq.rfl HEq.rfl HEq.rfl (α₀ + α S.k) B₂ (hAll S.k le_rfl)

/-- Uniform comparison of the correction size on two prefixes with the
original field and data sizes. -/
theorem landau_induction_budgets {α₀ α₁ αPrev αNext K B C c : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hPrev₀ : 0 ≤ αPrev) (hNext₀ : α₁ ≤ αNext)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hPrev : α₀ + αPrev ≤ K * (α₀ + α₁))
    (hNext : α₀ + αNext ≤ K * (α₀ + α₁))
    (hSmall : max 1 (max B (C * B)) * (K * (α₀ + α₁)) ≤ c)
    (hQuad : C * (1 + C * B * K) * (C * B * K) * (α₀ + α₁) ≤ 1) :
    let β := B * (α₀ + αPrev)
    0 ≤ αNext ∧ 0 ≤ β ∧ β ≤ c ∧ αNext ≤ c ∧ C * β ≤ c ∧
      C * (α₀ + C * β) * (C * β) ≤ α₀ + αNext := by
  let ε := α₀ + α₁
  let β := B * (α₀ + αPrev)
  let D := C * B * K
  have hε : 0 ≤ ε := add_nonneg hα₀ hα₁
  have hKε : 0 ≤ K * ε := mul_nonneg hK hε
  have hβ : 0 ≤ β := mul_nonneg hB (add_nonneg hα₀ hPrev₀)
  have hβ' : β ≤ B * (K * ε) := mul_le_mul_of_nonneg_left hPrev hB
  have hOne : (1 : ℝ) ≤ max 1 (max B (C * B)) := le_max_left _ _
  have hB' : B ≤ max 1 (max B (C * B)) := (le_max_left _ _).trans (le_max_right _ _)
  have hCB' : C * B ≤ max 1 (max B (C * B)) := (le_max_right _ _).trans (le_max_right _ _)
  have hNextC : αNext ≤ c := by
    have h := mul_le_mul_of_nonneg_right hOne hKε
    rw [one_mul] at h
    exact (le_add_of_nonneg_left hα₀).trans (hNext.trans (h.trans hSmall))
  have hCβ : C * β ≤ (C * B) * (K * ε) :=
    (mul_le_mul_of_nonneg_left hβ' hC).trans_eq (by ring)
  refine ⟨hα₁.trans hNext₀, hβ,
    hβ'.trans ((mul_le_mul_of_nonneg_right hB' hKε).trans hSmall), hNextC,
    hCβ.trans ((mul_le_mul_of_nonneg_right hCB' hKε).trans hSmall), ?_⟩
  have hCβD : C * β ≤ D * ε := hCβ.trans_eq (by dsimp only [D]; ring)
  have hαε : α₀ + C * β ≤ (1 + D) * ε := by
    have hα : α₀ ≤ ε := le_add_of_nonneg_right hα₁
    nlinarith only [hα, hCβD]
  calc
    C * (α₀ + C * β) * (C * β) ≤ C * ((1 + D) * ε) * (D * ε) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hαε hC) hCβD (mul_nonneg hC hβ)
      positivity
    _ = (C * (1 + D) * D * ε) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hQuad hε
    _ ≤ α₀ + αNext := by
      rw [one_mul]
      change α₀ + α₁ ≤ α₀ + αNext
      exact add_le_add_right hNext₀ α₀

end

end CoreLean.RetainedGauge
