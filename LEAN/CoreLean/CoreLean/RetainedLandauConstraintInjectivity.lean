module

public import CoreLean.RetainedLandauGaugeData
public import CoreLean.LandauConstraint

@[expose] public section

/-! The dependence of the layer data on their constraint field. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- Reading a particular layer requires only its bond values. -/
theorem layerConfig_congr_of_layer (S : SeqDom) (V V' : LBond S → GLN)
    (j : ℕ) (h : ∀ c : LBond S, c.scale = j → V c = V' c) :
    layerConfig S V j = layerConfig S V' j := by
  funext d x
  unfold layerConfig
  dsimp only
  split
  · rename_i hc
    exact h ⟨_, hc⟩ rfl
  · rfl

/-- A lower layer alone determines the next factor. -/
theorem constraintFactor_congr_of_lower (S : SeqDom) (V V' V₀ : LBond S → GLN)
    (j : ℕ) (h : ∀ c : LBond S, c.scale < j → V c = V' c) :
    constraintFactor S .mean V V₀ j = constraintFactor S .mean V' V₀ j := by
  cases j with
  | zero => rfl
  | succ n =>
    have he := layerConfig_congr_of_layer S V V' n (fun c hc => h c (by rw [hc]; exact Nat.lt_succ_self n))
    funext y
    simp only [constraintFactor, he]

/-- The quotient inside the logarithm for a chosen lower-layer factor. -/
def constraintQuotientWithFactor (S : SeqDom)
    (factor : (LBond S → GLN) → ℕ → Tor (ellT S.L S.mT) → GLN)
    (V V₀ : LBond S → GLN) (c : LBond S) : GLN :=
  (factor V c.scale c.val.2.1)⁻¹ * V c *
    factor V c.scale (S.bend c.scale c.val.2.1 c.val.2.2) * (V₀ c)⁻¹

/-- The constraint field determines the data when its logarithm recovers the
quotient and each endpoint factor reads only lower-layer data. -/
theorem constraintWithFactor_injective (S : SeqDom) (V V' V₀ : LBond S → GLN)
    (factor : (LBond S → GLN) → ℕ → Tor (ellT S.L S.mT) → GLN)
    (logUnit : GLN → Mat)
    (hLower : ∀ D D' j, (∀ c : LBond S, c.scale < j → D c = D' c) → factor D j = factor D' j)
    (hV : ∀ c, expU (logUnit (constraintQuotientWithFactor S factor V V₀ c)) =
      constraintQuotientWithFactor S factor V V₀ c)
    (hV' : ∀ c, expU (logUnit (constraintQuotientWithFactor S factor V' V₀ c)) =
      constraintQuotientWithFactor S factor V' V₀ c)
    (hEq : ∀ c : LBond S,
      (Complex.I * (c.ac : ℂ))⁻¹ • logUnit (constraintQuotientWithFactor S factor V V₀ c) =
      (Complex.I * (c.ac : ℂ))⁻¹ • logUnit (constraintQuotientWithFactor S factor V' V₀ c)) :
    V = V' := by
  let B (j : ℕ) := {c : LBond S // c.scale = j}
  let pack (D : LBond S → GLN) (j : ℕ) (c : B j) := D c.1
  let unpack (D : ∀ j, B j → GLN) (c : LBond S) := D c.scale ⟨c, rfl⟩
  let siteFactor (j : ℕ) (D : ∀ i, B i → GLN) := factor (unpack D) j
  let source (j : ℕ) (c : B j) := c.1.val.2.1
  let target (j : ℕ) (c : B j) := S.bend j (source j c) c.1.val.2.2
  have hm (j : ℕ) (D D' : ∀ i, B i → GLN) (h : ∀ i < j, D i = D' i) :
      siteFactor j D = siteFactor j D' :=
    hLower (unpack D) (unpack D') j
      (fun c hc => congrFun (h c.scale hc) ⟨c, rfl⟩)
  have hField (c : LBond S) : logUnit (constraintQuotientWithFactor S factor V V₀ c) =
      logUnit (constraintQuotientWithFactor S factor V' V₀ c) := by
    let z : ℂ := Complex.I * (c.ac : ℂ)
    have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr c.ac_pos.ne')
    have h := congrArg (fun M : Mat => z • M) (hEq c)
    change z • (z⁻¹ • logUnit (constraintQuotientWithFactor S factor V V₀ c)) =
      z • (z⁻¹ • logUnit (constraintQuotientWithFactor S factor V' V₀ c)) at h
    simpa only [smul_smul, mul_inv_cancel₀ hz, one_smul] using h
  have hExp (D : LBond S → GLN)
      (hD : ∀ c, expU (logUnit (constraintQuotientWithFactor S factor D V₀ c)) =
        constraintQuotientWithFactor S factor D V₀ c)
      (j : ℕ) (c : B j) :
      expU (LandauConstraint.bField logUnit siteFactor source target (pack D) (pack V₀) j c) =
        (siteFactor j (pack D) (source j c))⁻¹ * pack D j c * siteFactor j (pack D) (target j c) *
          (pack V₀ j c)⁻¹ := by
    obtain ⟨c, hj⟩ := c
    change c.scale = j at hj
    subst j
    exact hD c
  have hB (j : ℕ) (c : B j) :
      LandauConstraint.bField logUnit siteFactor source target (pack V) (pack V₀) j c =
        LandauConstraint.bField logUnit siteFactor source target (pack V') (pack V₀) j c := by
    obtain ⟨c, hj⟩ := c
    change c.scale = j at hj
    subst j
    exact hField c
  have h := LandauConstraint.data_injective logUnit expU siteFactor hm source target (pack V) (pack V')
    (pack V₀) (hExp V hV) (hExp V' hV') hB
  exact congrArg unpack h

/-- Equal constraint fields recover equal layer data whenever the exponential recovers
both defining quotients. -/
theorem constraintField_injective_of_exp_recovery (S : SeqDom) (V V' V₀ : LBond S → GLN)
    (hV : ∀ c, let Q := constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) V V₀ c
      expU (LogM (Q : Mat)) = Q)
    (hV' : ∀ c, let Q := constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) V' V₀ c
      expU (LogM (Q : Mat)) = Q)
    (hEq : constraintField S .mean V V₀ = constraintField S .mean V' V₀) : V = V' :=
  constraintWithFactor_injective S V V' V₀ (fun D => constraintFactor S .mean D V₀)
    (fun W => LogM (W : Mat)) (fun D D' j => constraintFactor_congr_of_lower S D D' V₀ j)
    hV hV' (congrFun hEq)

/-- The concrete constraint field determines its data on the canonical `LogM` chart. -/
theorem constraintField_injective_on_chart (S : SeqDom) (V V' V₀ : LBond S → GLN)
    (hV : ∀ c, let Q := constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) V V₀ c
      ‖(Q : Mat) - 1‖ < 1)
    (hV' : ∀ c, let Q := constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) V' V₀ c
      ‖(Q : Mat) - 1‖ < 1)
    (hEq : constraintField S .mean V V₀ = constraintField S .mean V' V₀) : V = V' := by
  apply constraintField_injective_of_exp_recovery S V V' V₀ _ _ hEq
  · intro c
    apply Units.ext
    exact exp_LogM (hV c)
  · intro c
    apply Units.ext
    exact exp_LogM (hV' c)

end

end CoreLean.RetainedGauge
