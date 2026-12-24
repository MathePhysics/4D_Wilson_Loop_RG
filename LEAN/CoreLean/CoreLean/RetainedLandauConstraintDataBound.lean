module

public import CoreLean.RetainedLandauConstraintIdentity
public import CoreLean.LandauConstraint
public import CoreLean.CentralBond
public import CoreLean.RetainedAxialSmallness
public import CoreLean.RetainedAdmissibleReal
public import CoreLean.RetainedPrincipalConstraint

@[expose] public section

/-! The exact norm bound for the constraint field of layer data. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  PairConcrete RelativeAverage BlockPaths LatticePaths AxialReference RetainedInteriorStraddling
  LevelsBridge AxialStraightLattice SFBounds WalkLocal RegularAverages RetainedCloseTransports
  LatticeKappa RetainedAxialSmallness
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "logUnit" => fun W : GLN => LogM (W : Mat)

/-- The quotient is in the real logarithm chart and the constraint has the stated norm. -/
def LayerConstraintDataBoundAt (S : SeqDom) (U₀ : Cfg[S])
    (V : LBond S → GLN) (α₁ r_G : ℝ) : Prop :=
  ∀ c : LBond S,
    ‖(constraintDataQuotient S V (layerData S U₀) c : Mat) - 1‖ ≤ r_G ∧
    ‖(c.ac : ℂ) • principalConstraintField S V (layerData S U₀) c‖ ≤ 480 * (S.L : ℝ) * α₁ ∧
    principalConstraintField S V (layerData S U₀) c = constraintField S .mean V (layerData S U₀) c ∧
    let Q := constraintQuotientWithFactor S (principalConstraintFactor S (layerData S U₀))
      V (layerData S U₀) c
    spectrum ℂ (Q : Mat) ⊆ Complex.slitPlane ∧
      Q = constraintDataQuotient S V (layerData S U₀) c

/-- A mean of real small logarithms exponentiates in G and retains their common norm bound. -/
theorem expMeanLog_mem_near_of_lie_ratios (S : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (ratio : Pts (hS S) → GLN) {R : ℝ}
    (hR : 0 ≤ R) (hSmall : R < Real.log 2)
    (hEach : ∀ x, ∃ Z ∈ G.lie, ratio x = expU (Complex.I • Z) ∧ ‖Z‖ ≤ R) :
    expMeanLog S ratio ∈ G.carrier ∧ ‖(expMeanLog S ratio : Mat) - 1‖ ≤ R := by
  classical
  choose Z hZ hExp hNorm using hEach
  let w : ℝ := ((S.L : ℝ) ^ 4)⁻¹
  let ζ : Mat := (w : ℂ) • ∑ x, Z x
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hζ : ζ ∈ G.lie := G.smul_mem_lie
    (sum_mem_lie G hGc Finset.univ Z (fun x _ => hZ x)) w
  have hCard : (Fintype.card (Pts (hS S)) : ℝ) = (S.L : ℝ) ^ 4 := by
    rw [card_pts, ← L_eq S]
    push_cast
    rfl
  have hζNorm : ‖ζ‖ ≤ R := by
    unfold ζ
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
    have hs : ‖∑ x, Z x‖ ≤ (S.L : ℝ) ^ 4 * R := calc
      _ ≤ ∑ x, ‖Z x‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Pts (hS S), R := Finset.sum_le_sum fun x _ => hNorm x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hCard]
    calc
      _ ≤ w * ((S.L : ℝ) ^ 4 * R) := mul_le_mul_of_nonneg_left hs hw
      _ = R := by
        have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
        dsimp only [w]
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hL), one_mul]
  have hLog (x : Pts (hS S)) : LogM (ratio x : Mat) = Complex.I • Z x := by
    have hs : ‖Complex.I • Z x‖ < Real.log 2 := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (hNorm x).trans_lt hSmall
    rw [hExp x, expU_val, LogM_exp hs]
  have hMean : expMeanLog S ratio = expU (Complex.I • ζ) := by
    unfold expMeanLog ζ
    rw [show (fun x => LogM (ratio x : Mat)) = (fun x => Complex.I • Z x) from funext hLog,
      ← Finset.smul_sum, smul_comm]
    congr 2
    simp [w, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [hMean]
  refine ⟨exp_mem_of_lie G hζ, ?_⟩
  have hHerm : IsSelfAdjoint ζ := hζ.1
  have h := CentralBond.norm_exp_sub_exp_le ζ 0 hHerm (by simp)
  simp only [smul_zero, NormedSpace.exp_zero, sub_zero] at h
  exact h.trans hζNorm

/-- The norm of the defining logarithm follows from the two endpoint estimates. -/
theorem constraintField_bound_of_endpointFactors (S : SeqDom) (G : GaugeGroup N)
    (V V₀ : LBond S → GLN) (c : LBond S) {α₁ r_G : ℝ}
    (hα₁ : 0 ≤ α₁) (hV : V c ∈ G.carrier) (hV₀ : V₀ c ∈ G.carrier)
    (hData : ‖((V c * (V₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    (hFactors : ∀ p ∈ ({c.val.2.1, S.bend c.scale c.val.2.1 c.val.2.2} :
        Finset (Tor (ellT S.L S.mT))),
      constraintFactor S .mean V V₀ c.scale p ∈ G.carrier ∧
      ‖(constraintFactor S .mean V V₀ c.scale p : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α₁)
    (hSmall : (96 * Real.pi * S.L + 1) * α₁ ≤ r_G)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ∀ r : ℝ, ‖(W : Mat) - 1‖ ≤ r → r ≤ r_G →
      ‖(1 / Complex.I : ℂ) • LogM (W : Mat)‖ ≤ Real.pi / 2 * r) :
    ‖(constraintDataQuotient S V V₀ c : Mat) - 1‖ ≤ r_G ∧
      ‖(c.ac : ℂ) • constraintField S .mean V V₀ c‖ ≤ 480 * S.L * α₁ := by
  classical
  let p := c.val.2.1
  let q := S.bend c.scale c.val.2.1 c.val.2.2
  let a := constraintFactor S .mean V V₀ c.scale p
  let b := constraintFactor S .mean V V₀ c.scale q
  let v := V c
  let v₀ := V₀ c
  let W := constraintDataQuotient S V V₀ c
  obtain ⟨ha, hda⟩ := hFactors p (by simp [p, q])
  obtain ⟨hb, hdb⟩ := hFactors q (by simp [p, q])
  have hW : W ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem ha) hV) hb)
      (G.carrier.inv_mem hV₀)
  have he : W = a⁻¹ * (v * v₀⁻¹) * (v₀ * b * v₀⁻¹) := by
    change a⁻¹ * v * b * v₀⁻¹ = _
    group
  have hNorm : ‖(W : Mat) - 1‖ ≤ (96 * Real.pi * S.L + 1) * α₁ := by
    rw [he]
    have haU : IsU a := G.unitary _ ha
    have hv : IsU v := G.unitary _ hV
    have hv₀ : IsU v₀ := G.unitary _ hV₀
    have hvU : IsU (v * v₀⁻¹) := hv.mul hv₀.inv
    have h₁ := norm_mul_sub_one_le (h := v₀ * b * v₀⁻¹) (haU.inv.mul hvU)
    have h₂ := norm_mul_sub_one_le (h := v * v₀⁻¹) haU.inv
    rw [norm_inv_sub_one' haU] at h₂
    rw [norm_conj_sub_one' (G.unitary _ hV₀)] at h₁
    change ‖((a⁻¹ * (v * v₀⁻¹) * (v₀ * b * v₀⁻¹) : GLN) : Mat) - 1‖ ≤ _
    linarith only [h₁, h₂, hda, hdb, hData]
  refine ⟨hNorm.trans hSmall, ?_⟩
  have hNormLog := hLog W hW _ hNorm hSmall
  have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
  have hScale : (c.ac : ℂ) * (Complex.I * (c.ac : ℂ))⁻¹ = 1 / Complex.I := by
    field_simp [hc, Complex.I_ne_zero]
  change ‖(c.ac : ℂ) • ((Complex.I * (c.ac : ℂ))⁻¹ • LogM (W : Mat))‖ ≤ _
  rw [smul_smul, hScale]
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  exact hNormLog.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (LandauConstraint.constant_rep hL) hα₁)

private theorem lowerConstraintChart_reference (S : SeqDom) (G : GaugeGroup N)
    (U₀ : Cfg[S]) {n : ℕ} (d : Fin 4) (basePoint : Fin 4 → ℤ) {α t : ℝ}
    (hSize : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n)
    (hChart : AdmissibleChartLevels G S U₀ 0 (n + 1) d basePoint ((S.L : ℝ) ^ 2 * α) t) :
    let base := baseOf (hS S) S.mT S.k basePoint (n + 1)
    let z := img (hS S) (base n) n 0
    let V := VBchain (hS S) S.mT S.k G U₀ n
    (∀ ν x, BoxBond z (hS S) d ν x → averaged S U₀ n ν x = V ν x) ∧
      BlockHolonomies.PlaqBoundHS V (boxR z (loD (hS S)) (hiD (hS S) d d)) (2 * α) := by
  intro base z V
  have hTop := RB_top S (n + 1) d
  constructor
  · intro ν x hx
    obtain ⟨w, hw, h₀, h₁, rfl⟩ := box_site hSize (base n) hTop.1 hTop.2.1 hTop.2.2 hx
    exact (hChart.1 n (Nat.le_succ n) ν w ⟨hw, h₀, h₁⟩).1
  · intro μ ν x hx
    have H := hChart.2.1 n (Nat.lt_succ_self n) d 0 hTop μ ν x hx
    have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    have hLen : (↑(2 * hS S + 1 : ℕ) : ℝ) = (S.L : ℝ) := by rw [← L_eq S]
    rw [show n + 1 - n = 1 by omega, pow_one, hLen] at H
    exact H.trans_eq (by field_simp [hL])

-- The same lower-level data and close-transport theorem apply at either exterior endpoint.
/-- Bounds on the mean factor made from the actual data on an exterior endpoint block. -/
theorem constraintFactorExterior_mem_near_of_interior_data (S : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (U₀ : Cfg[S]) (V : LBond S → GLN)
    (hU₀ : IsGField G U₀) (hV : ∀ c, V c ∈ G.carrier)
    (exteriorRight : Bool) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {n : ℕ} (hn : n < S.k) (d : Fin 4) (basePoint : Fin 4 → ℤ)
    {α₀ α₁ ρ_G t : ℝ} (hClose : CloseTransportsAt G ρ_G)
    (hh : 1 ≤ hS S) (hSize : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n)
    (hChart : AdmissibleChartLevels G S U₀ 0 (n + 1) d basePoint ((S.L : ℝ) ^ 2 * α₀) t)
    (hα₁ : 0 ≤ α₁)
    (hCurv : 2 * α₀ ≤ ρ_G / (200 * Real.sqrt N * (S.L : ℝ) ^ 2))
    (hTransport : α₁ ≤ ρ_G / (24 * Real.pi * S.L))
    (hSmall : 48 * Real.pi * (S.L : ℝ) * α₁ < Real.log 2)
    (hData : ∀ c : LBond S, c.val.2.1 ∈ S.Ω c.scale →
      S.bend c.scale c.val.2.1 c.val.2.2 ∈ S.Ω c.scale →
      ‖((V c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) :
    let base := baseOf (hS S) S.mT S.k basePoint (n + 1)
    let left := base (n + 1)
    let right := left + unit _ d
    let p := levelPoint S (n + 1) (if exteriorRight then right else left)
    let q := levelPoint S (n + 1) (if exteriorRight then left else right)
    p ∉ S.Ω (n + 1) → q ∈ S.Ω (n + 1) →
    constraintFactor S .mean V (layerData S U₀) (n + 1) p ∈ G.carrier ∧
      ‖(constraintFactor S .mean V (layerData S U₀) (n + 1) p : Mat) - 1‖ ≤
        48 * Real.pi * S.L * α₁ ∧
      principalConstraintFactor S (layerData S U₀) V (n + 1) p =
        constraintFactor S .mean V (layerData S U₀) (n + 1) p := by
  intro base left right p q hOut hIn
  let V₀ := layerData S U₀
  let y := if exteriorRight then right else left
  let z := img (hS S) (base n) n 0
  let zExterior := up (hS S) S.mT S.k n y
  let F := layerConfig S V n
  let F₀ := layerConfig S V₀ n
  let W := VBchain (hS S) S.mT S.k G U₀ n
  have hn' := Nat.succ_le_of_lt hn
  have hSmallSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
  have hz : up (hS S) S.mT S.k n left = z := by
    rw [show left = base (n + 1) from rfl, base_up (hS S) S.mT S.k basePoint
      (n + 1) n (Nat.lt_succ_self n) hn]
    dsimp only [z]
    rw [img, show qt (hS S) n 0 = 0 by funext i; simp [qt], ofs_zero]
  have hzExt : zExterior = if exteriorRight then nextCentre z (hS S) d else z := by
    cases exteriorRight
    · exact hz
    · rw [← hz]
      exact (SFCov.ofs_up_single _ _ _ _ hn left d).symm
  have hpTL : p ∈ S.TL (n + 1) := levelPoint_mem_lattice S hn' y
  have hpCoord : crd S (n + 1) p = y := levelCoordinates S hn' y
  have hNear : dist p q ≤ sp S.L S.k (n + 1) := by
    have hEnd : levelPoint S (n + 1) right =
        S.bend (n + 1) (levelPoint S (n + 1) left) d := by
      rw [show right = left + unit _ d from rfl, levelPoint_step S hn', SFBounds.bend_eq_step]
    have H := S.dist_bend (n + 1) (levelPoint S (n + 1) left) d
    rw [← hEnd] at H
    cases exteriorRight
    · exact H
    · change dist (levelPoint S (n + 1) right) (levelPoint S (n + 1) left) ≤ _
      rwa [dist_comm]
  have hChild (x : Level[S,n]) (hx : x ∈ block zExterior (hS S)) : levelPoint S n x ∈ S.Γ n := by
    have H := constraintExterior_child_layer S hRM hn hpTL hOut hIn hNear
    dsimp only at H
    rw [hpCoord] at H
    have hx' : Bm zExterior (hS S) x := by
      obtain ⟨a, rfl⟩ := (block_coordinates _ _ _).1 hx
      exact bm_ofs hSmallSize (offP_inM _ a)
    exact H x hx'
  obtain ⟨hRef, hPlaq⟩ := lowerConstraintChart_reference S G U₀ d basePoint hSize hChart
  have hBox : block zExterior (hS S) ⊆ boxR z (loD (hS S)) (hiD (hS S) d d) := by
    have hlo : loD (hS S) = loB (hS S) := rfl
    have hhi : hiD (hS S) d d = hiB (hS S) d := by funext i; simp [hiD, hiB]
    rw [hlo, hhi, hzExt]
    cases exteriorRight
    · exact left_subset z (hS S) d
    · exact right_subset z (hS S) d
  have hMatch (μ : Fin 4) (x : Level[S,n])
      (hx : x ∈ block zExterior (hS S)) (hx' : x + unit _ μ ∈ block zExterior (hS S)) :
      F₀ μ x = W μ x := by
    have hb (s : Level[S,n]) (hs : s ∈ block zExterior (hS S)) :
        Bm (ofs z (endW (hS S) d exteriorRight)) (hS S) s := by
      have hZ : ofs z (endW (hS S) d exteriorRight) = zExterior := by
        rw [hzExt]
        cases exteriorRight
        · simp [endW, ofs_zero]
        · rfl
      rw [hZ]
      obtain ⟨a, rfl⟩ := (block_coordinates _ _ _).1 hs
      exact bm_ofs hSmallSize (offP_inM _ a)
    have h₀ := hChild x hx
    have h₁ := hChild _ hx'
    have hLayer : IsLayerBond S (n, levelPoint S n x, μ) := by
      change n ≤ S.k ∧ levelPoint S n x ∈ S.TL n ∧
        (levelPoint S n x ∈ S.Ω n ∨ levelPoint S n x + step S n μ ∈ S.Ω n) ∧
        levelPoint S n x ∉ S.Ω (n + 1) ∧ levelPoint S n x + step S n μ ∉ S.Ω (n + 1)
      rw [← levelPoint_step S hn.le x μ]
      exact ⟨hn.le, h₀.1.2, Or.inl h₀.1.1, h₀.2, h₁.2⟩
    rw [show F₀ μ x = averaged S U₀ n μ x by
      simp only [F₀, layerConfig, dite_eq_left hLayer, V₀, layerData]
      change averaged S U₀ n μ (crd S n (levelPoint S n x)) = averaged S U₀ n μ x
      rw [levelCoordinates S hn.le x]]
    exact hRef μ x (boxBond_of_end hSmallSize exteriorRight (hb x hx) (hb _ hx'))
  have hW := VBchain_mem (hS S) S.mT S.k G hGc U₀ hU₀ n
  have hF₀ (b : Bond (nn (hS S) S.mT S.k n)) (hb : b.site ∈ block zExterior (hS S))
      (hb' : b.plus ∈ block zExterior (hS S)) : F₀.val b ∈ G.carrier := by
    rw [val_eq_of_pos hMatch b hb hb']
    exact hW.val_mem b
  have hF : IsGField G F := by
    intro μ x
    dsimp only [F, layerConfig]
    split_ifs
    · exact hV _
    · exact G.carrier.one_mem
  have hPlaq₀ : BlockHolonomies.PlaqBoundHS F₀ (block zExterior (hS S)) (2 * α₀) := by
    intro μ ν x hx
    have h1 := hMatch μ x hx.1 hx.2.1
    have h2 := hMatch ν (x + unit _ μ) hx.2.1 hx.2.2.2
    have h3 := hMatch μ (x + unit _ ν) hx.2.2.1 (by
      rw [show x + unit _ ν + unit _ μ = x + unit _ μ + unit _ ν by abel]
      exact hx.2.2.2)
    have h4 := hMatch ν x hx.1 hx.2.2.1
    rw [plaq_eq, h1, h2, h3, h4, ← plaq_eq]
    exact hPlaq μ ν x ⟨hBox hx.1, hBox hx.2.1, hBox hx.2.2.1, hBox hx.2.2.2⟩
  have hRelativePos (μ : Fin 4) (x : Level[S,n])
      (hx : x ∈ block zExterior (hS S)) (hx' : x + unit _ μ ∈ block zExterior (hS S)) :
      ‖((F μ x * (F₀ μ x)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
    have h₀ := hChild x hx
    have h₁ := hChild _ hx'
    have hb : SequenceIndex.IsLayerBond S (n, levelPoint S n x, μ) := by
      change n ≤ S.k ∧ levelPoint S n x ∈ S.TL n ∧
        (levelPoint S n x ∈ S.Ω n ∨ levelPoint S n x + step S n μ ∈ S.Ω n) ∧
        levelPoint S n x ∉ S.Ω (n + 1) ∧ levelPoint S n x + step S n μ ∉ S.Ω (n + 1)
      rw [← levelPoint_step S hn.le x μ]
      exact ⟨hn.le, h₀.1.2, Or.inl h₀.1.1, h₀.2, h₁.2⟩
    have hEnd : S.bend n (levelPoint S n x) μ ∈ S.Ω n := by
      rw [SFBounds.bend_eq_step, ← levelPoint_step S hn.le x μ]
      exact h₁.1.1
    have H := hData (⟨(n, levelPoint S n x, μ), hb⟩ : LBond S) h₀.1.1 hEnd
    simpa only [F, F₀, layerConfig, dite_eq_left hb] using H
  have hRelative (b : Bond (nn (hS S) S.mT S.k n)) (hb : b.site ∈ block zExterior (hS S))
      (hb' : b.plus ∈ block zExterior (hS S)) :
      ‖((F.val b * (F₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
    rcases b with ⟨x, μ, b⟩
    cases b
    · let b : Bond (nn (hS S) S.mT S.k n) := ⟨x, μ, false⟩
      have hbRev : b.rev.site + unit _ μ ∈ block zExterior (hS S) := by
        change x - unit _ μ + unit _ μ ∈ _
        rwa [sub_add_cancel]
      have h := hRelativePos μ b.rev.site hb' hbRev
      change ‖((F.val b.rev * (F₀.val b.rev)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ at h
      rw [Config.val_rev, Config.val_rev, inv_inv] at h
      let g := F.val b
      let g₀ := F₀.val b
      have hg : IsU g := G.unitary _ (hF.val_mem b)
      have hg₀ : IsU g₀ := G.unitary _ (hF₀ b hb hb')
      have he : g⁻¹ * g₀ = g⁻¹ * ((g * g₀⁻¹)⁻¹) * (g⁻¹)⁻¹ := by group
      change ‖((g⁻¹ * g₀ : GLN) : Mat) - 1‖ ≤ α₁ at h
      rw [he, norm_conj_sub_one' hg.inv, norm_inv_sub_one' (hg.mul hg₀.inv)] at h
      exact h
    · exact hRelativePos μ x hb hb'
  have hClose' := hClose F₀ F zExterior (hS S) α₁ hh
    (fun b hb hb' => ⟨hF₀ b hb hb', hF.val_mem b⟩)
    (fun μ ν x hx => (hPlaq₀ μ ν x hx).trans (by simpa only [← L_eq S] using hCurv))
    hRelative (by simpa only [← L_eq S] using hTransport)
  have hMean := expMeanLog_mem_near_of_lie_ratios S G hGc
    (fun x => trans F zExterior (hS S) x * (trans F₀ zExterior (hS S) x)⁻¹)
    (by positivity : 0 ≤ 48 * Real.pi * (S.L : ℝ) * α₁) hSmall
    (fun x => by simpa only [← L_eq S] using (hClose' x).2.2)
  have hFactor : constraintFactor S .mean V V₀ (n + 1) p ∈ G.carrier ∧
      ‖(constraintFactor S .mean V V₀ (n + 1) p : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α₁ := by
    simp only [constraintFactor, ite_eq_right hOut, hpCoord, blockTransport]
    exact hMean
  refine ⟨hFactor.1, hFactor.2, principalConstraintFactor_eq_of_ratios S V V₀ n p ?_⟩
  dsimp only
  rw [hpCoord]
  intro x
  obtain ⟨Z, _, hZ, hNorm⟩ := (hClose' x).2.2
  rw [blockTransport, blockTransport, hZ, expU_val]
  apply norm_exp_sub_one_lt_one
  have h := hNorm.trans_lt (by simpa only [← L_eq S] using hSmall)
  simpa [norm_smul] using h

/-- The original bound when every layer datum is nearby. -/
theorem constraintFactorExterior_mem_near_of_chart (S : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (U₀ : Cfg[S]) (V : LBond S → GLN)
    (hU₀ : IsGField G U₀) (hV : ∀ c, V c ∈ G.carrier)
    (exteriorRight : Bool) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {n : ℕ} (hn : n < S.k) (d : Fin 4) (basePoint : Fin 4 → ℤ)
    {α₀ α₁ ρ_G t : ℝ} (hClose : CloseTransportsAt G ρ_G)
    (hh : 1 ≤ hS S) (hSize : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n)
    (hChart : AdmissibleChartLevels G S U₀ 0 (n + 1) d basePoint ((S.L : ℝ) ^ 2 * α₀) t)
    (hα₁ : 0 ≤ α₁)
    (hCurv : 2 * α₀ ≤ ρ_G / (200 * Real.sqrt N * (S.L : ℝ) ^ 2))
    (hTransport : α₁ ≤ ρ_G / (24 * Real.pi * S.L))
    (hSmall : 48 * Real.pi * (S.L : ℝ) * α₁ < Real.log 2)
    (hData : ∀ c, ‖((V c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) :
    let base := baseOf (hS S) S.mT S.k basePoint (n + 1)
    let left := base (n + 1)
    let right := left + unit _ d
    let p := levelPoint S (n + 1) (if exteriorRight then right else left)
    let q := levelPoint S (n + 1) (if exteriorRight then left else right)
    p ∉ S.Ω (n + 1) → q ∈ S.Ω (n + 1) →
    constraintFactor S .mean V (layerData S U₀) (n + 1) p ∈ G.carrier ∧
      ‖(constraintFactor S .mean V (layerData S U₀) (n + 1) p : Mat) - 1‖ ≤
        48 * Real.pi * S.L * α₁ ∧
      principalConstraintFactor S (layerData S U₀) V (n + 1) p =
        constraintFactor S .mean V (layerData S U₀) (n + 1) p := by
  exact constraintFactorExterior_mem_near_of_interior_data S G hGc U₀ V hU₀ hV exteriorRight hRM hn
    d basePoint hClose hh hSize hChart hα₁ hCurv hTransport hSmall (fun c _ _ => hData c)

/-- The base field in any actual layer-bond chart gives G-valued layer data. -/
theorem layerData_mem_of_chart (S : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (U₀ : Cfg[S]) (hU₀ : IsGField G U₀) (c : LBond S) (basePoint : Fin 4 → ℤ)
    (A : Forms[S]) (α t : ℝ)
    (hBase : baseOf (hS S) S.mT S.k basePoint c.scale c.scale = crd S c.scale c.val.2.1)
    (hLevels : AdmissibleChartLevels G S U₀ A c.scale c.val.2.2 basePoint α t) :
    layerData S U₀ c ∈ G.carrier := by
  let j := c.scale
  let d := c.val.2.2
  let p := c.val.2.1
  let base := baseOf (hS S) S.mT S.k basePoint j
  have hBaseTop : img (hS S) (base j) j 0 = crd S j p := by
    rw [img, show qt (hS S) j 0 = 0 by funext i; simp [qt], ofs_zero]
    exact hBase
  have h := (hLevels.1 j le_rfl d 0 (RB_top S j d)).1
  change averaged S U₀ j d (img (hS S) (base j) j 0) =
    VBchain (hS S) S.mT S.k G U₀ j d (img (hS S) (base j) j 0) at h
  rw [hBaseTop] at h
  change averaged S U₀ j d (crd S j p) ∈ G.carrier
  rw [h]
  exact VBchain_mem (hS S) S.mT S.k G hGc U₀ hU₀ j d _

/-- Both endpoint factors are in the reference chart using only the data of
layer bonds internal to their own region. -/
theorem retained_layerConstraintFactors_of_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c_rep r_G : ℝ, 0 < c_rep ∧ 0 < r_G ∧ r_G ≤ 1 / 4 ∧
      (∀ W : GLN, W ∈ G.carrier → ∀ r : ℝ, ‖(W : Mat) - 1‖ ≤ r → r ≤ r_G →
        (1 / Complex.I) • LogM (W : Mat) ∈ G.lie ∧
        ‖(1 / Complex.I) • LogM (W : Mat)‖ ≤ Real.pi / 2 * r) ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (V : LBond S → GLN) (α₀ α₁ : ℝ),
      0 ≤ α₀ → α₀ ≤ c_rep → 0 ≤ α₁ → α₁ ≤ c_rep →
      IsGField G U₀ →
      LayerConstraintRowPlaquettes S U₀ α₀ →
      (∀ c, V c ∈ G.carrier) →
      (∀ c : LBond S, c.val.2.1 ∈ S.Ω c.scale → S.bend c.scale c.val.2.1 c.val.2.2 ∈ S.Ω c.scale →
        ‖((V c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      (96 * Real.pi * S.L + 1) * α₁ ≤ r_G ∧
      ∀ c : LBond S, layerData S U₀ c ∈ G.carrier ∧
        ∀ side : Bool,
          let p := if side then S.bend c.scale c.val.2.1 c.val.2.2 else c.val.2.1
          constraintFactor S .mean V (layerData S U₀) c.scale p ∈ G.carrier ∧
          ‖(constraintFactor S .mean V (layerData S U₀) c.scale p : Mat) - 1‖ ≤
            48 * Real.pi * S.L * α₁ ∧
          principalConstraintFactor S (layerData S U₀) V c.scale p =
            constraintFactor S .mean V (layerData S U₀) c.scale p := by
  obtain ⟨δ, hδ, hChart⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  obtain ⟨ρ_G, hρ_G, hClose⟩ := retained_close_transports G hGc
  obtain ⟨r_G, hr_G, hr_G', hLog⟩ := log_mem_lie G hGc
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cChart := δ / L ^ 2
  let cCurv := ρ_G / (400 * Real.sqrt N * L ^ 2)
  let cTransport := ρ_G / (24 * Real.pi * L)
  let cSmall := Real.log 2 / (96 * Real.pi * L)
  let cNear := r_G / (96 * Real.pi * L + 1)
  let c_rep := min cChart (min cCurv (min cTransport (min cSmall cNear)))
  refine ⟨c_rep, r_G, lt_min (by dsimp [cChart]; positivity)
    (lt_min (by dsimp [cCurv]; positivity) (lt_min (by dsimp [cTransport]; positivity)
      (lt_min (by dsimp [cSmall]; positivity) (by dsimp [cNear]; positivity)))), hr_G, hr_G', (fun W hW r hNear hr => ⟨(hLog W hW r hNear hr).1,
      (hLog W hW r hNear hr).2.1⟩), ?_⟩
  intro S hEq hSize hRM U₀ V α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀ hP hV hData
  have hSL : (S.L : ℝ) = L := by
    change (S.L : ℝ) = (↑(2 * h + 1 : ℕ) : ℝ)
    rw [L_eq S, hEq]
  have hα₀Chart : (S.L : ℝ) ^ 2 * α₀ ≤ δ := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hL _)).1 (hα₀c.trans (min_le_left _ _))
  have hα₀Curv : 2 * α₀ ≤ ρ_G / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) := by
    rw [hSL]
    have hh := hα₀c.trans ((min_le_right _ _).trans (min_le_left _ _) : c_rep ≤ cCurv)
    refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    dsimp only [cCurv]
    field_simp [hsN.ne', hL.ne']
    <;> ring
  have hα₁Transport : α₁ ≤ ρ_G / (24 * Real.pi * S.L) := by
    rw [hSL]
    exact hα₁c.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα₁Small : 48 * Real.pi * (S.L : ℝ) * α₁ < Real.log 2 := by
    rw [hSL]
    have H := hα₁c.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))) : c_rep ≤ cSmall)
    refine ((mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 48 * Real.pi * L)).trans_eq ?_).trans_lt
      (show Real.log 2 / 2 < Real.log 2 by linarith)
    dsimp only [cSmall]
    field_simp [Real.pi_ne_zero, hL.ne']
    <;> ring
  have hα₁Near : (96 * Real.pi * S.L + 1) * α₁ ≤ r_G := by
    rw [hSL, mul_comm]
    apply (le_div_iff₀ (show 0 < 96 * Real.pi * L + 1 by positivity)).1
    exact hα₁c.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨hα₁Near, ?_⟩
  intro c
  let t := δ / (2 * L)
  have ht : 0 < t := div_pos hδ (by positivity)
  have htδ : (S.L : ℝ) * t ≤ δ := by
    rw [hSL]
    have he : L * t = δ / 2 := by dsimp only [t]; field_simp [hL.ne']
    rw [he]
    linarith
  obtain ⟨basePoint, hBase, hLevels⟩ := hChart S hEq (fun l _ => hSize l) hRM U₀ α₀ t hα₀ hα₀Chart hU₀
    ht.le htδ 0 (by simp; exact ht) c (hP c)
  let j := c.scale
  let d := c.val.2.2
  let p := c.val.2.1
  let q := S.bend j p d
  let V₀ := layerData S U₀
  have hV₀ : V₀ c ∈ G.carrier := layerData_mem_of_chart S G hGc U₀ hU₀ c basePoint _ _ _ hBase hLevels
  have hSome : p ∈ S.Ω j ∨ q ∈ S.Ω j := by
    change p ∈ S.Ω j ∨ S.bend j p d ∈ S.Ω j
    rw [SFBounds.bend_eq_step]
    exact c.property.2.2.1
  have hEndpoint (side : Bool) :
      let pSide := if side then q else p
      constraintFactor S .mean V V₀ j pSide ∈ G.carrier ∧
        ‖(constraintFactor S .mean V V₀ j pSide : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α₁ ∧
        principalConstraintFactor S V₀ V j pSide = constraintFactor S .mean V V₀ j pSide := by
    intro pSide
    by_cases hInside : pSide ∈ S.Ω j
    · have he : principalConstraintFactor S V₀ V j pSide = 1 ∧
          constraintFactor S .mean V V₀ j pSide = 1 := by
        cases hLevel : j with
        | zero => exact ⟨rfl, rfl⟩
        | succ n =>
          rw [hLevel] at hInside
          simp [principalConstraintFactor, constraintFactor, hInside]
      rw [he.1, he.2, Units.val_one, sub_self, norm_zero]
      exact ⟨G.carrier.one_mem, by positivity, rfl⟩
    · cases hLevel : j with
      | zero =>
        exfalso
        apply hInside
        rw [hLevel, S.Ω_zero]
        exact Set.mem_univ _
      | succ n =>
        have hn : n < S.k := by
          have H : j ≤ S.k := c.property.1
          omega
        have hBase' : baseOf (hS S) S.mT S.k basePoint (n + 1) (n + 1) = crd S (n + 1) p := by
          change baseOf (hS S) S.mT S.k basePoint j j = crd S j p at hBase
          rwa [hLevel] at hBase
        have hChart' :
            AdmissibleChartLevels G S U₀ 0 (n + 1) d basePoint ((S.L : ℝ) ^ 2 * α₀) ((S.L : ℝ) * t) := by
          change AdmissibleChartLevels G S U₀ (aC S • (0 : Form1 N (SequenceAverages.N0 S)))
            j d basePoint ((S.L : ℝ) ^ 2 * α₀) ((S.L : ℝ) * t) at hLevels
          simpa only [smul_zero, hLevel] using hLevels
        have hLeftTL : p ∈ S.TL (n + 1) := by
          have H : p ∈ S.TL j := c.property.2.1
          rwa [hLevel] at H
        have hnTop : n + 1 ≤ S.k := by omega
        have hLeft : levelPoint S (n + 1) (baseOf (hS S) S.mT S.k basePoint (n + 1) (n + 1)) = p := by
          rw [hBase', levelPoint_crd S hnTop hLeftTL]
        have hRight : levelPoint S (n + 1) (baseOf (hS S) S.mT S.k basePoint (n + 1) (n + 1) +
            unit _ d) = q := by
          rw [levelPoint_step S hnTop, hLeft, ← SFBounds.bend_eq_step]
          simp only [q, hLevel]
        have H := constraintFactorExterior_mem_near_of_interior_data S G hGc U₀ V hU₀ hV side hRM
          hn d basePoint (hClose ρ_G hρ_G le_rfl) (by simpa [hEq] using hh) (hSize n) hChart'
          hα₁ hα₀Curv hα₁Transport hα₁Small hData
        rw [hLevel] at hSome hInside
        cases side
        · have hOut : p ∉ S.Ω (n + 1) := hInside
          have hIn : q ∈ S.Ω (n + 1) := hSome.resolve_left hOut
          simpa [V₀, pSide, hLeft, hRight] using H (by simpa [hLeft] using hOut) (by simpa [hRight] using hIn)
        · have hOut : q ∉ S.Ω (n + 1) := hInside
          have hIn : p ∈ S.Ω (n + 1) := hSome.resolve_right hOut
          simpa [V₀, pSide, hLeft, hRight] using H (by simpa [hRight] using hOut) (by simpa [hLeft] using hIn)
  exact ⟨hV₀, hEndpoint⟩

/-- The original endpoint factors under the whole-torus plaquette hypotheses. -/
theorem retained_layerConstraintFactors_of_interior_data (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c_rep r_G : ℝ, 0 < c_rep ∧ 0 < r_G ∧ r_G ≤ 1 / 4 ∧
      (∀ W : GLN, W ∈ G.carrier → ∀ r : ℝ, ‖(W : Mat) - 1‖ ≤ r → r ≤ r_G →
        (1 / Complex.I) • LogM (W : Mat) ∈ G.lie ∧
        ‖(1 / Complex.I) • LogM (W : Mat)‖ ≤ Real.pi / 2 * r) ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (V : LBond S → GLN) (α₀ α₁ : ℝ),
      0 ≤ α₀ → α₀ ≤ c_rep → 0 ≤ α₁ → α₁ ≤ c_rep →
      IsGField G U₀ →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ c, V c ∈ G.carrier) →
      (∀ c : LBond S, c.val.2.1 ∈ S.Ω c.scale → S.bend c.scale c.val.2.1 c.val.2.2 ∈ S.Ω c.scale →
        ‖((V c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      (96 * Real.pi * S.L + 1) * α₁ ≤ r_G ∧
      ∀ c : LBond S, layerData S U₀ c ∈ G.carrier ∧
        ∀ side : Bool,
          let p := if side then S.bend c.scale c.val.2.1 c.val.2.2 else c.val.2.1
          constraintFactor S .mean V (layerData S U₀) c.scale p ∈ G.carrier ∧
          ‖(constraintFactor S .mean V (layerData S U₀) c.scale p : Mat) - 1‖ ≤
            48 * Real.pi * S.L * α₁ ∧
          principalConstraintFactor S (layerData S U₀) V c.scale p =
            constraintFactor S .mean V (layerData S U₀) c.scale p := by
  obtain ⟨c_rep,r_G,hc,hr_G,hr_G',hLog,hChart⟩ :=
    retained_layerConstraintFactors_of_row_plaquettes G hGc h hh
  refine ⟨c_rep,r_G,hc,hr_G,hr_G',hLog,?_⟩
  intro S hS hSize hRM U₀ V α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀ hP
  exact hChart S hS hSize hRM U₀ V α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀
    (LayerConstraintRowPlaquettes.of_layers S U₀ α₀ hP)

/-- The constraint field of G-valued layer data lies in the real logarithm chart and
satisfies the manuscript's bound with the constant 480L. -/
theorem retained_layerConstraintData_bound_of_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c_rep r_G : ℝ, 0 < c_rep ∧ 0 < r_G ∧ r_G ≤ 1 / 4 ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (V : LBond S → GLN) (α₀ α₁ : ℝ),
      0 ≤ α₀ → α₀ ≤ c_rep → 0 ≤ α₁ → α₁ ≤ c_rep →
      IsGField G U₀ →
      LayerConstraintRowPlaquettes S U₀ α₀ →
      (∀ c, V c ∈ G.carrier) →
      (∀ c, ‖((V c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      LayerConstraintDataBoundAt S U₀ V α₁ r_G := by
  obtain ⟨c_rep, r_G, hc, hr_G, hr_G', hLog, hChart⟩ :=
    retained_layerConstraintFactors_of_row_plaquettes G hGc h hh
  refine ⟨c_rep, r_G, hc, hr_G, hr_G', ?_⟩
  intro S hEq hSize hRM U₀ V α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀ hP hV hData c
  let V₀ := layerData S U₀
  let p := c.val.2.1
  let q := S.bend c.scale p c.val.2.2
  let j := c.scale
  obtain ⟨hα₁Near, hEach⟩ :=
    hChart S hEq hSize hRM U₀ V α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀ hP hV (fun d _ _ => hData d)
  obtain ⟨hV₀, hEndpoint⟩ := hEach c
  have hFactors y (hy : y ∈ ({p, q} : Finset (Tor (ellT S.L S.mT)))) :
      constraintFactor S .mean V V₀ j y ∈ G.carrier ∧
        ‖(constraintFactor S .mean V V₀ j y : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α₁ := by
    have H : y = p ∨ y = q := by simpa using hy
    rcases H with rfl | rfl
    · exact ⟨(hEndpoint false).1, (hEndpoint false).2.1⟩
    · exact ⟨(hEndpoint true).1, (hEndpoint true).2.1⟩
  have h := constraintField_bound_of_endpointFactors S G V V₀ c hα₁ (hV c) hV₀ (hData c) hFactors
    hα₁Near (fun W hW r hNear hr => (hLog W hW r hNear hr).2)
  have hNear : ‖(constraintDataQuotient S V V₀ c : Mat) - 1‖ < 1 :=
    h.1.trans_lt (hr_G'.trans_lt (by norm_num))
  have h₀ : principalConstraintFactor S V₀ V j p = constraintFactor S .mean V V₀ j p :=
    (hEndpoint false).2.2
  have h₁ : principalConstraintFactor S V₀ V j q = constraintFactor S .mean V V₀ j q :=
    (hEndpoint true).2.2
  have hQuotient : constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c =
      constraintDataQuotient S V V₀ c := by
    unfold constraintQuotientWithFactor constraintDataQuotient
    exact congrArg₂ (fun g g' => g⁻¹ * V c * g' * (V₀ c)⁻¹) h₀ h₁
  have hPrincipal := principalConstraintField_eq_on_chart S V V₀ c h₀ h₁ hNear
  refine ⟨h.1, ?_, hPrincipal, ?_, hQuotient⟩
  · rw [hPrincipal]
    exact h.2
  · rw [hQuotient]
    exact Logarithm.principalLog_domain_of_norm_lt_one hNear

/-- The constraint data estimate under the whole-torus plaquette hypotheses. -/
theorem retained_layerConstraintData_bound (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c_rep r_G : ℝ, 0 < c_rep ∧ 0 < r_G ∧ r_G ≤ 1 / 4 ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (V : LBond S → GLN) (α₀ α₁ : ℝ),
      0 ≤ α₀ → α₀ ≤ c_rep → 0 ≤ α₁ → α₁ ≤ c_rep →
      IsGField G U₀ →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ c, V c ∈ G.carrier) →
      (∀ c, ‖((V c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      LayerConstraintDataBoundAt S U₀ V α₁ r_G := by
  obtain ⟨c_rep,r_G,hc_rep,hr_G,hr_G',hBound⟩ :=
    retained_layerConstraintData_bound_of_row_plaquettes G hGc h hh
  refine ⟨c_rep,r_G,hc_rep,hr_G,hr_G',?_⟩
  intro S hS hSize hRM U₀ V α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀ hP
  exact hBound S hS hSize hRM U₀ V α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀
    (LayerConstraintRowPlaquettes.of_layers S U₀ α₀ hP)

/-- The representative identity and its 480L bound from the plaquettes
of the averaging rows and determining regions. -/
theorem retained_layerRepresentative_constraint_of_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ c_rep : ℝ, 0 < ρ ∧ 0 < c_rep ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α₀ α₁ t : ℝ),
      0 ≤ α₀ → (S.L : ℝ) ^ 2 * α₀ ≤ ρ → α₀ ≤ c_rep →
      0 ≤ α₁ → α₁ ≤ c_rep → 0 ≤ t → (S.L : ℝ) * t ≤ ρ →
      IsGField G U₀ → LayerConstraintRowPlaquettes S U₀ α₀ →
      ∀ D : Set Fine[S], AdmissibilityPlaquettesOn S U₀ D α₀ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      (∀ μ x, A μ x ∈ G.lie) →
      ∀ (u : Fine[S] → GLN), (∀ x, u x ∈ G.carrier) → Admissible S .mean U₀ u →
      let W := (AverageHolo.moveC U₀ (aC S • A)).gauge u
      IsGField G W → LayerConstraintRowPlaquettes S W α₀ → InAxialGauge S .mean U₀ W →
      (∀ c, ‖((layerData S W c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      (∀ c, ‖(c.ac : ℂ) • relativeAverage S U₀ A c‖ < Real.log 2) →
    relativeAverage S U₀ A = constraintField S .mean (layerData S W) (layerData S U₀) ∧
      (∀ c, ‖(c.ac : ℂ) • relativeAverage S U₀ A c‖ ≤ 480 * (S.L : ℝ) * α₁) ∧
      relativeAverage S U₀ A = principalConstraintField S (layerData S W) (layerData S U₀) ∧
      ∀ c, expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U₀ A c)) =
        constraintQuotientWithFactor S (principalConstraintFactor S (layerData S U₀))
          (layerData S W) (layerData S U₀) c := by
  obtain ⟨ρc, hρc, hChart⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  obtain ⟨ρd, hρd, hDomain⟩ := admissibleFactors_and_domains_of_real_of_local_plaquettes G hGc h hh
  obtain ⟨c_rep, r_G, hc, -, -, hBound⟩ := retained_layerConstraintData_bound_of_row_plaquettes G hGc h hh
  refine ⟨min ρc ρd, c_rep, lt_min hρc hρd, hc, ?_⟩
  intro S hEq hSize hRM U₀ α₀ α₁ t hα₀ hα₀ρ hα₀c hα₁ hα₁c ht htρ hU₀ hP₀ D hLocal A hA hLie u hu hAdm
    W hW hP hAx hData hSmall
  have hαc := hα₀ρ.trans (min_le_left ρc ρd)
  have htc := htρ.trans (min_le_left ρc ρd)
  have hαd := hα₀ρ.trans (min_le_right ρc ρd)
  have htd := htρ.trans (min_le_right ρc ρd)
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hDom := (hDomain S hEq hSize hRM' U₀ α₀ t hα₀ hαd hU₀ D hLocal ht htd A hA hLie).2 u hu
  have htpos : 0 < t := (mul_nonneg (vectorBlockSpacing_pos S 0).le (norm_nonneg _)).trans_lt (hA 0 0)
  have hV (c : LBond S) : layerData S W c ∈ G.carrier := by
    obtain ⟨basePoint, hBase, hLevels⟩ := hChart S hEq (fun l _ => hSize l) hRM W α₀ t hα₀ hαc hW ht htc 0
      (by simpa using htpos) c (hP c)
    exact layerData_mem_of_chart S G hGc W hW c basePoint _ _ _ hBase hLevels
  have hIdentity (c : LBond S) : LayerConstraintIdentityAt S U₀ A u c := by
    obtain ⟨basePoint, hBase, hLevels⟩ :=
      hChart S hEq (fun l _ => hSize l) hRM U₀ α₀ t hα₀ hαc hU₀ ht htc A hA c (hP₀ c)
    exact retained_layerConstraintIdentityAt_of_chart S G U₀ A u c basePoint hRM
      (fun l _ => hSize l) hAdm hAx hDom hBase hLevels
  have hEq' : relativeAverage S U₀ A = constraintField S .mean (layerData S W) (layerData S U₀) :=
    funext fun c => (hIdentity c).2 (hSmall c)
  have hDataBound := hBound S hEq hSize hRM U₀ (layerData S W) α₀ α₁ hα₀ hα₀c hα₁ hα₁c hU₀ hP₀ hV hData
  refine ⟨hEq', ?_, hEq'.trans ?_, ?_⟩
  · intro c
    rw [congrFun hEq' c, ← (hDataBound c).2.2.1]
    exact (hDataBound c).2.1
  · funext c
    exact (hDataBound c).2.2.1.symm
  · intro c
    exact (hIdentity c).1.trans (hDataBound c).2.2.2.2.symm

/-- The representative identity and its 480L bound in the same regular weighted chart. -/
theorem retained_layerRepresentative_constraint (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ c_rep : ℝ, 0 < ρ ∧ 0 < c_rep ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U₀ : Cfg[S]) (α₀ α₁ t : ℝ),
      0 ≤ α₀ → (S.L : ℝ) ^ 2 * α₀ ≤ ρ → α₀ ≤ c_rep →
      0 ≤ α₁ → α₁ ≤ c_rep → 0 ≤ t → (S.L : ℝ) * t ≤ ρ →
      RegularField S hG U₀ α₀ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      (∀ μ x, A μ x ∈ G.lie) →
      ∀ (u : Fine[S] → GLN), (∀ x, u x ∈ G.carrier) → Admissible S .mean U₀ u →
      let W := (AverageHolo.moveC U₀ (aC S • A)).gauge u
      RegularField S hG W α₀ → InAxialGauge S .mean U₀ W →
      (∀ c, ‖((layerData S W c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
      (∀ c, ‖(c.ac : ℂ) • relativeAverage S U₀ A c‖ < Real.log 2) →
    relativeAverage S U₀ A = constraintField S .mean (layerData S W) (layerData S U₀) ∧
      (∀ c, ‖(c.ac : ℂ) • relativeAverage S U₀ A c‖ ≤ 480 * (S.L : ℝ) * α₁) ∧
      relativeAverage S U₀ A = principalConstraintField S (layerData S W) (layerData S U₀) ∧
      ∀ c, expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U₀ A c)) =
        constraintQuotientWithFactor S (principalConstraintFactor S (layerData S U₀))
          (layerData S W) (layerData S U₀) c := by
  obtain ⟨ρ,c_rep,hρ,hc_rep,hConstraint⟩ := retained_layerRepresentative_constraint_of_row_plaquettes G hGc h hh
  refine ⟨ρ,c_rep,hρ,hc_rep,?_⟩
  intro S hS hSize hRM U₀ α₀ α₁ t hα₀ hα₀ρ hα₀c hα₁ hα₁c ht htρ hU₀ A hA hLie u hu hAdm W hW
  exact hConstraint S hS hSize hRM U₀ α₀ α₁ t hα₀ hα₀ρ hα₀c hα₁ hα₁c ht htρ hU₀.1
    (LayerConstraintRowPlaquettes.of_layers S U₀ α₀ (fun j hj => (hU₀.2 j hj).1))
    Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U₀ α₀ hU₀) A hA hLie u hu hAdm hW.1
    (LayerConstraintRowPlaquettes.of_layers S W α₀ (fun j hj => (hW.2 j hj).1))

end

end CoreLean.RetainedGauge
