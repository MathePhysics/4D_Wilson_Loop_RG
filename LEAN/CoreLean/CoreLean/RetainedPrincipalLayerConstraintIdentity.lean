import CoreLean.RetainedAdmissiblePrincipalRepresentative
import CoreLean.RetainedLandauConstraintIdentity
import CoreLean.RetainedInteriorAveragesStep
import CoreLean.RetainedPrincipalConstraint

/-! The principal relative average and the layer data of the admissible representative. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
open LatticePaths BlockPaths RelativeAverage AxialReference RetainedInteriorStraddling
open SFBounds PairConcrete Logarithm
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "LevelN[" S "," j "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S) j
local notation "slitLog" => (fun W : GLN => principalLog (W : Mat))
local notation "seriesLog" => (fun W : GLN => LogM (W : Mat))

/-- The normalized relative ratio on a bond at level `j`. Its numerator is the
level field obtained from the principal site-factor recursion. -/
def principalRelativeRatio (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (j : ℕ)
    (μ : Fin 4) (x : Level[S,j]) : GLN :=
  (principalAdmissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) j).1 μ x *
    (averaged S U₀ j μ x)⁻¹

/-- The scaled relative forms, with the prescribed fine generator at level zero
and the principal exponent of the normalized ratio at higher levels. -/
def principalScaledRelativeForm (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) :
    ∀ j, Form1 N (LevelN[S,j])
  | 0 => aC S • A
  | n + 1 => fun μ x => (1 / Complex.I : ℂ) • slitLog (principalRelativeRatio S U₀ A (n + 1) μ x)

/-- The physical principal relative average on the positive layer bonds. -/
def principalRelativeAverage (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (c : LBond S) : Mat :=
  (c.ac : ℂ)⁻¹ • principalScaledRelativeForm S U₀ A c.scale c.val.2.2 (crd S c.scale c.val.2.1)

/-- The logarithm defining the principal relative form on a layer bond.
Level zero uses the original fine form directly. -/
def PrincipalRelativeLogDomainAt (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (c : LBond S) : Prop :=
  0 < c.scale → spectrum ℂ
    (principalRelativeRatio S U₀ A c.scale c.val.2.2 (crd S c.scale c.val.2.1) : Mat) ⊆ Complex.slitPlane

/-- The exponential and logarithmic statements of `lem:landau-constraint(i)`
for the actual principal representative and its layer data. -/
def PrincipalLayerConstraintIdentityAt (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (c : LBond S) : Prop :=
  let W := AverageHolo.moveC U₀ (aC S • A)
  let u := principalAdmissibleTransformation S .mean U₀ W
  let V := layerData S (W.gauge u)
  let V₀ := layerData S U₀
  expU (Complex.I • ((c.ac : ℂ) • principalRelativeAverage S U₀ A c)) =
    constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c ∧
  (‖(c.ac : ℂ) • principalRelativeAverage S U₀ A c‖ < Real.log 2 →
    principalRelativeAverage S U₀ A c = principalConstraintField S V V₀ c)

/-- The defining exponent recovers the normalized field on the principal log domain. -/
theorem principalRelativeForm_normalized (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (j : ℕ)
    (μ : Fin 4) (x : Level[S,j])
    (hDomain : 0 < j → spectrum ℂ (principalRelativeRatio S U₀ A j μ x : Mat) ⊆ Complex.slitPlane) :
    (principalAdmissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) j).1 μ x =
      AverageHolo.moveC (averaged S U₀ j) (principalScaledRelativeForm S U₀ A j) μ x := by
  cases j with
  | zero => rfl
  | succ n =>
    have hLog := expU_principalLog_eq (principalRelativeRatio S U₀ A (n + 1) μ x) (hDomain (by omega))
    rw [AverageHolo.moveC, principalScaledRelativeForm, smul_smul,
      mul_one_div_cancel Complex.I_ne_zero, one_smul, hLog, principalRelativeRatio]
    group

theorem principalRelativeAverage_scaled (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (c : LBond S) :
    (c.ac : ℂ) • principalRelativeAverage S U₀ A c =
      principalScaledRelativeForm S U₀ A c.scale c.val.2.2 (crd S c.scale c.val.2.1) := by
  rw [principalRelativeAverage, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr c.ac_pos.ne'),
    one_smul]

/-- One principal relative average with the earlier forms expressed in lattice units. -/
def principalRelativeStep (S : SeqDom) (U₀ : Cfg[S]) (j : ℕ) (B : Form1 N (LevelN[S,j]))
    (μ : Fin 4) (y : Level[S,j + 1]) : GLN :=
  let F := AverageHolo.moveC (averaged S U₀ j) B
  let r := principalAdmissibleStepFactor S .mean U₀ j F
  ((Mcfg (hS S) S.mT S.k (fun _ => True) seriesLog j F).gauge (fun w => (r w)⁻¹)) μ y *
    (averaged S U₀ (j + 1) μ y)⁻¹

/-- The principal form satisfies the relative-average recursion on a bond as soon as
the principal logarithms used by its preceding two-block region are defined. -/
theorem principalScaledRelativeForm_step (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    {j : ℕ} (hj : j < S.k) (hSize : 4 * hS S + 2 ≤ LevelN[S,j])
    (μ : Fin 4) (y : Level[S,j + 1])
    (hDomain : ∀ ν x, BoxBond (up (hS S) S.mT S.k j y) (hS S) μ ν x → 0 < j →
      spectrum ℂ (principalRelativeRatio S U₀ A j ν x : Mat) ⊆ Complex.slitPlane) :
    principalScaledRelativeForm S U₀ A (j + 1) μ y =
      (1 / Complex.I : ℂ) • slitLog (principalRelativeStep S U₀ j (principalScaledRelativeForm S U₀ A j) μ y) := by
  let W := AverageHolo.moveC U₀ (aC S • A)
  let F := (principalAdmissibleFactorData S .mean U₀ W j).1
  let F' := AverageHolo.moveC (averaged S U₀ j) (principalScaledRelativeForm S U₀ A j)
  let z := up (hS S) S.mT S.k j y
  let z' := up (hS S) S.mT S.k j (y + unit _ μ)
  have hF (ν : Fin 4) (x : Level[S,j]) (hx : BoxBond z (hS S) μ ν x) : F ν x = F' ν x :=
    principalRelativeForm_normalized S U₀ A j ν x (hDomain ν x hx)
  have hz' : cPlus z μ (hS S) = z' := SFCov.ofs_up_single (hS S) S.mT S.k j hj y μ
  have hNext : Mcfg (hS S) S.mT S.k (fun _ => True) seriesLog j F μ y =
      Mcfg (hS S) S.mT S.k (fun _ => True) seriesLog j F' μ y := by
    rw [Mcfg_LogM, Mcfg_LogM]
    exact avgM_local hSize fun ν x hx hx' => hF ν x ⟨hx, hx'⟩
  have h₀ := trans_local hSize (fun ν x hx hx' => hF ν x ⟨Or.inl hx, Or.inl hx'⟩)
  have h₁ := trans_local (y := z') hSize (fun ν x hx hx' => hF ν x
    ⟨Or.inr (bp_of_bm_plus hSize (by rwa [hz'])), Or.inr (bp_of_bm_plus hSize (by rwa [hz']))⟩)
  let step (V : Config N (LevelN[S,j])) := principalAdmissibleStepFactor S .mean U₀ j V
  have hStep₀ : step F y = step F' y := by
    change expMeanLogWith S slitLog (fun x => trans F z (hS S) x * _) =
      expMeanLogWith S slitLog (fun x => trans F' z (hS S) x * _)
    simp only [h₀]
  have hStep₁ : step F (y + unit _ μ) = step F' (y + unit _ μ) := by
    change expMeanLogWith S slitLog (fun x => trans F z' (hS S) x * _) =
      expMeanLogWith S slitLog (fun x => trans F' z' (hS S) x * _)
    simp only [h₁]
  change (1 / Complex.I : ℂ) • slitLog (((Mcfg (hS S) S.mT S.k (fun _ => True) seriesLog j F).gauge
        (fun w => (step F w)⁻¹)) μ y * (averaged S U₀ (j + 1) μ y)⁻¹) =
    (1 / Complex.I : ℂ) • slitLog (((Mcfg (hS S) S.mT S.k (fun _ => True) seriesLog j F').gauge
        (fun w => (step F' w)⁻¹)) μ y * (averaged S U₀ (j + 1) μ y)⁻¹)
  simp only [Config.gauge, hStep₀, hStep₁, hNext]

/-- The combined fine gauge and principal site factor at a coarse endpoint. -/
def principalRepresentativeEndpointFactor (S : SeqDom) (U₀ W : Cfg[S])
    (j : ℕ) (x : Tor (ellT S.L S.mT)) : GLN :=
  principalAdmissibleTransformation S .mean U₀ W (crd S 0 x) *
    (principalAdmissibleFactorData S .mean U₀ W j).2 (crd S j x)

private def PrincipalTopFormula (S : SeqDom) (U₀ W : Cfg[S]) : Prop :=
  ∀ p : BPt S, principalAdmissibleTransformation S .mean U₀ W (crd S 0 p.val.2) =
    ((principalAdmissibleFactorData S .mean U₀ W p.val.1).2 (crd S p.val.1 p.val.2))⁻¹

private theorem principalRepresentativeEndpointFactor_one (S : SeqDom) (U₀ W : Cfg[S])
    (hTop : PrincipalTopFormula S U₀ W) {j : ℕ} (hj : j ≤ S.k)
    {p : Tor (ellT S.L S.mT)} (hp : p ∈ S.Γ j) :
    principalRepresentativeEndpointFactor S U₀ W j p = 1 := by
  have H := hTop (⟨(j, p), hj, hp⟩ : BPt S)
  unfold principalRepresentativeEndpointFactor
  rw [show principalAdmissibleTransformation S .mean U₀ W (crd S 0 p) =
    ((principalAdmissibleFactorData S .mean U₀ W j).2 (crd S j p))⁻¹ from H, inv_mul_cancel]

private theorem principalRepresentativeEndpointFactor_coord (S : SeqDom) (U₀ W : Cfg[S])
    {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    principalRepresentativeEndpointFactor S U₀ W j (levelPoint S j x) =
      principalAdmissibleTransformation S .mean U₀ W (SFCov.ups (hS S) S.mT S.k j x) *
        (principalAdmissibleFactorData S .mean U₀ W j).2 x := by
  unfold principalRepresentativeEndpointFactor
  rw [← ups_crd S hj (levelPoint_mem_lattice S hj x), levelCoordinates S hj x]

private theorem principalRepresentativeAverage_at_level (S : SeqDom) (U₀ W : Cfg[S])
    {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (x : Level[S,j]) :
    averaged S (W.gauge (principalAdmissibleTransformation S .mean U₀ W)) j μ x =
      principalRepresentativeEndpointFactor S U₀ W j (levelPoint S j x) *
        (principalAdmissibleFactorData S .mean U₀ W j).1 μ x *
      (principalRepresentativeEndpointFactor S U₀ W j (levelPoint S j (x + unit _ μ)))⁻¹ := by
  let u := principalAdmissibleTransformation S .mean U₀ W
  have hAvg : averaged S (W.gauge u) j =
      (averaged S W j).gauge (u ∘ SFCov.ups (hS S) S.mT S.k j) :=
    SFCov.Mpow_gauge _ _ _ W u j hj
  change averaged S (W.gauge u) j μ x = _
  rw [hAvg, averaged_eq_gauge_factorDataWith S .mean slitLog U₀ W j hj,
    principalRepresentativeEndpointFactor_coord S U₀ W hj x,
    principalRepresentativeEndpointFactor_coord S U₀ W hj (x + unit _ μ)]
  simp only [Config.gauge, Function.comp_apply, u]
  group

/-- The layer configuration agrees with the actual averaged field on a bond whose
two endpoints both lie in the layer. -/
private theorem layerConfig_data_eq_averaged_of_layer (S : SeqDom) (T : Cfg[S])
    {n : ℕ} (hn : n ≤ S.k) (μ : Fin 4) (x : Level[S,n])
    (hx : levelPoint S n x ∈ S.Γ n) (hx' : levelPoint S n (x + unit _ μ) ∈ S.Γ n) :
    layerConfig S (layerData S T) n μ x = averaged S T n μ x := by
  have hLayer : IsLayerBond S (n, levelPoint S n x, μ) := by
    change n ≤ S.k ∧ levelPoint S n x ∈ S.TL n ∧
      (levelPoint S n x ∈ S.Ω n ∨ levelPoint S n x + SequenceIndex.step S n μ ∈ S.Ω n) ∧
      levelPoint S n x ∉ S.Ω (n + 1) ∧ levelPoint S n x + SequenceIndex.step S n μ ∉ S.Ω (n + 1)
    rw [← levelPoint_step S hn x μ]
    exact ⟨hn, hx.1.2, Or.inl hx.1.1, hx.2, hx'.2⟩
  simp only [layerConfig, dite_eq_left hLayer, layerData]
  change averaged S T n μ (crd S n (levelPoint S n x)) = averaged S T n μ x
  rw [levelCoordinates S hn x]

set_option maxHeartbeats 750000 in
-- The exterior block is read in the preceding layer at both orientations.
private theorem principalRepresentativeEndpointFactor_eq_exterior (S : SeqDom)
    (U₀ W : Cfg[S]) (hTop : PrincipalTopFormula S U₀ W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {n : ℕ} (hn : n < S.k) (hSize : 4 * hS S + 2 ≤ LevelN[S,n])
    {p q : Tor (ellT S.L S.mT)} (hp : p ∈ S.TL (n + 1))
    (hOut : p ∉ S.Ω (n + 1)) (hIn : q ∈ S.Ω (n + 1)) (hNear : dist p q ≤ sp S.L S.k (n + 1)) :
    principalRepresentativeEndpointFactor S U₀ W (n + 1) p =
      principalConstraintFactor S (layerData S U₀)
        (layerData S (W.gauge (principalAdmissibleTransformation S .mean U₀ W))) (n + 1) p := by
  let u := principalAdmissibleTransformation S .mean U₀ W
  let y := crd S (n + 1) p
  let z := up (hS S) S.mT S.k n y
  let F := (principalAdmissibleFactorData S .mean U₀ W n).1
  let V := layerData S (W.gauge u)
  let V₀ := layerData S U₀
  have hy : levelPoint S (n + 1) y = p := levelPoint_crd S hn.succ_le hp
  have hz : levelPoint S n z = p := (levelPoint_up S hn y).trans hy
  have hChild : ∀ x : Level[S,n], Bm z (hS S) x → levelPoint S n x ∈ S.Γ n :=
    constraintExterior_child_layer S hRM hn hp hOut hIn hNear
  have hBm : Bm z (hS S) z := by
    simpa only [ofs_zero] using bm_ofs (y := z) hSize (inM_zero (hS S))
  have hPrev : p ∈ S.Γ n := hz ▸ hChild z hBm
  have hzCoord : crd S n p = z := hz ▸ levelCoordinates S hn.le z
  have hCenter := principalRepresentativeEndpointFactor_one S U₀ W hTop hn.le hPrev
  change u (crd S 0 p) * (principalAdmissibleFactorData S .mean U₀ W n).2 (crd S n p) = 1 at hCenter
  rw [hzCoord] at hCenter
  have hAgree (μ : Fin 4) (x : Level[S,n]) (hx : Bm z (hS S) x)
      (hx' : Bm z (hS S) (x + unit _ μ)) : layerConfig S V n μ x = F μ x := by
    have h₁ := hChild x hx
    have h₂ := hChild (x + unit _ μ) hx'
    rw [layerConfig_data_eq_averaged_of_layer S (W.gauge u) hn.le μ x h₁ h₂,
      principalRepresentativeAverage_at_level S U₀ W hn.le μ x,
      principalRepresentativeEndpointFactor_one S U₀ W hTop hn.le h₁,
      principalRepresentativeEndpointFactor_one S U₀ W hTop hn.le h₂, _root_.inv_one, one_mul, mul_one]
  have hV := trans_local hSize hAgree
  have hV₀ := trans_local hSize (fun μ x hx hx' =>
    layerConfig_data_eq_averaged_of_layer S U₀ hn.le μ x (hChild x hx) (hChild _ hx'))
  change u (crd S 0 p) * ((principalAdmissibleFactorData S .mean U₀ W n).2 z *
      principalAdmissibleStepFactor S .mean U₀ n F y) = principalConstraintFactor S V₀ V (n + 1) p
  rw [← mul_assoc, hCenter, one_mul]
  simp only [admissibleStepFactorWith, principalConstraintFactor, ite_eq_right hOut,
    blockTransport, expMeanLogWith, y]
  rw [show (fun x : Pts (hS S) => slitLog (trans (layerConfig S V n) z (hS S) x *
      (trans (layerConfig S V₀ n) z (hS S) x)⁻¹)) =
      (fun x => slitLog (trans F z (hS S) x * (trans (averaged S U₀ n) z (hS S) x)⁻¹)) from
      funext fun x => by rw [hV x, hV₀ x]]

private theorem principalRepresentativeEndpointFactor_eq_at_layer_end (S : SeqDom)
    (U₀ W : Cfg[S]) (hTop : PrincipalTopFormula S U₀ W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hSize : ∀ n < S.k, 4 * hS S + 2 ≤ LevelN[S,n])
    {j : ℕ} (hj : j ≤ S.k) {p q : Tor (ellT S.L S.mT)} (hp : p ∈ S.TL j)
    (hpNext : p ∉ S.Ω (j + 1)) (hIn : p ∈ S.Ω j ∨ q ∈ S.Ω j)
    (hNear : dist p q ≤ sp S.L S.k j) :
    principalRepresentativeEndpointFactor S U₀ W j p =
      principalConstraintFactor S (layerData S U₀)
        (layerData S (W.gauge (principalAdmissibleTransformation S .mean U₀ W))) j p := by
  by_cases hΩ : p ∈ S.Ω j
  · rw [principalRepresentativeEndpointFactor_one S U₀ W hTop hj ⟨⟨hΩ, hp⟩, hpNext⟩]
    cases j
    · rfl
    · simp [principalConstraintFactor, hΩ]
  · cases j with
    | zero => exfalso; exact hΩ (by simp [S.Ω_zero])
    | succ n =>
      exact principalRepresentativeEndpointFactor_eq_exterior S U₀ W hTop hRM
        (Nat.lt_of_succ_le hj) (hSize n (Nat.lt_of_succ_le hj)) hp hΩ (hIn.resolve_left hΩ) hNear

set_option maxHeartbeats 800000 in
-- The positive layer bond uses the same endpoint assertion at both ends.
private theorem principalLayerConstraintIdentityAt_of_top (S : SeqDom) (U₀ : Cfg[S])
    (A : Forms[S]) (c : LBond S)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hSize : ∀ n < S.k, 4 * hS S + 2 ≤ LevelN[S,n])
    (hTop : PrincipalTopFormula S U₀ (AverageHolo.moveC U₀ (aC S • A)))
    (hDomain : PrincipalRelativeLogDomainAt S U₀ A c) :
    PrincipalLayerConstraintIdentityAt S U₀ A c := by
  let W := AverageHolo.moveC U₀ (aC S • A)
  let u := principalAdmissibleTransformation S .mean U₀ W
  let V := layerData S (W.gauge u)
  let V₀ := layerData S U₀
  let j := c.scale
  let p := c.val.2.1
  let μ := c.val.2.2
  let q := S.bend j p μ
  have hj : j ≤ S.k := c.property.1
  have hp : p ∈ S.TL j := c.property.2.1
  have hq : q ∈ S.TL j := S.bend_mem hp μ
  have he : p + SequenceIndex.step S j μ = q := (SFBounds.bend_eq_step S j p μ).symm
  have hIn : p ∈ S.Ω j ∨ q ∈ S.Ω j := by rw [← he]; exact c.property.2.2.1
  have hNext : p ∉ S.Ω (j + 1) := c.property.2.2.2.1
  have hNext' : q ∉ S.Ω (j + 1) := by rw [← he]; exact c.property.2.2.2.2
  have hNear : dist p q ≤ sp S.L S.k j := S.dist_bend j p μ
  have hMul := principalRepresentativeEndpointFactor_eq_at_layer_end S U₀ W hTop hRM
    hSize hj hp hNext hIn hNear
  have hMul' := principalRepresentativeEndpointFactor_eq_at_layer_end S U₀ W hTop hRM
    hSize hj hq hNext' hIn.symm (by rwa [dist_comm])
  have hLoc : levelPoint S j (crd S j p + unit _ μ) = q := by
    rw [levelPoint_step S hj, levelPoint_crd S hj hp, he]
  have hV := principalRepresentativeAverage_at_level S U₀ W hj μ (crd S j p)
  rw [hLoc, levelPoint_crd S hj hp, hMul, hMul', principalRelativeForm_normalized S U₀ A j μ (crd S j p) hDomain]
    at hV
  change V c = principalConstraintFactor S V₀ V j p *
    (expU (Complex.I • principalScaledRelativeForm S U₀ A j μ (crd S j p)) * V₀ c) *
    (principalConstraintFactor S V₀ V j q)⁻¹ at hV
  have hExp : expU (Complex.I • ((c.ac : ℂ) • principalRelativeAverage S U₀ A c)) =
      constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c := by
    rw [principalRelativeAverage_scaled]
    change _ = (principalConstraintFactor S V₀ V j p)⁻¹ * V c *
      principalConstraintFactor S V₀ V j q * (V₀ c)⁻¹
    rw [hV]
    group
    rfl
  refine ⟨hExp, ?_⟩
  intro hSmall
  have hZ : ‖Complex.I • ((c.ac : ℂ) • principalRelativeAverage S U₀ A c)‖ < Real.log 2 := by
    simpa [norm_smul] using hSmall
  have hScale : Complex.I * (c.ac : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr c.ac_pos.ne')
  change principalRelativeAverage S U₀ A c = (Complex.I * (c.ac : ℂ))⁻¹ •
    principalLog (constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c : Mat)
  rw [← hExp, expU_val, principalLog_eq_LogM (norm_exp_sub_one_lt_one hZ), LogM_exp hZ,
    smul_smul Complex.I (c.ac : ℂ), smul_smul, inv_mul_cancel₀ hScale, one_smul]

/-- `lem:landau-constraint(i)` with the principal relative form and the actual
layer data of the canonical principal admissible representative. -/
theorem retained_principal_layerConstraintIdentityAt (S : SeqDom) (U₀ : Cfg[S])
    (A : Forms[S]) (c : LBond S) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hDomain : PrincipalRelativeLogDomainAt S U₀ A c) :
    PrincipalLayerConstraintIdentityAt S U₀ A c := by
  apply principalLayerConstraintIdentityAt_of_top S U₀ A c hRM _ _ hDomain
  · exact fun n hn => (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S hn)
  · intro p
    have H := admissibleTransformationWith_top S .mean slitLog U₀ (AverageHolo.moveC U₀ (aC S • A)) p
    rwa [ups_crd S p.property.1 p.property.2.1.2] at H

end

end CoreLean.RetainedGauge
