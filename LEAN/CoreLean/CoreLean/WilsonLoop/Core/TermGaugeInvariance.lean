module

public import CoreLean.WilsonLoop.Core.DensityAxialBackground
public import CoreLean.WilsonLoop.Core.LabelBoundaryCovariance
public import CoreLean.WilsonLoop.Core.PairAction
public import CoreLean.WilsonLoop.Core.TermStepIdentity
public import CoreLean.NearDataGeom

@[expose] public section

/-!
# The factor `Φ` of a term of a density is gauge invariant

The proof of `lem:step-term` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, "The identity of the step") verifies the hypothesis of
`thm:step-identity` on the factor `Φ`: `Φ(V_n^u) = Φ(V_n)` for the gauge transformations `u` of `T^{(n)}` which are `id` at the points of `T^{(n+1)}`
and outside the blocks of the points of `T^{(n+1)}` in `𝕋 ∖ Z'^{∼5}_n`. With `ũ = u` on the block `B^n(z)` of every `z ∈ T^{(n)}`, the background at
`V_n^u` is `U_n^ũ`, the action, the regular terms, and the `𝐑`-terms are invariant, and so are the boundary and relic terms, since the fluctuation
fields of the label lie on bonds in `Z_n`, where `ũ = id`, and the boundary fields of `U_n^ũ` are those of `U_n` transformed by `ũ`.

## Main statements

* `BoundaryFamily.IsBoundaryShape.apply_gauge_eq`: a boundary term takes the same value at `(q^w, F, h')` and at `(q, F, h)` if `h' = Ad_w h` on
  the bonds `𝖲_i`, and `w` is `id` at the bonds of `F` and at the anchors.
* `Label.Formation.boundaryFields_gauge`: the boundary fields of a formation are covariant at a configuration at which they are defined.
* `Label.backgroundField_update_gauge`: the background of a label at the data with `V_n^u` on the layer `n` is the transform by `ũ` of the
  background at the data with `V_n`.
* **`CoreTerm.IsDensityTerm.isStepGaugeInvariant`**: for a term of a density with the axial background, the factor `Φ` has the invariance which
  `thm:step-identity` asks (`DensityTerm.ComponentForm.IsStepGaugeInvariant`).
* `CoreTerm.IsDensityTerm.exponent_eq_of_gauge`: the exponent of a term of a density takes the same value at two fields of the term whose
  backgrounds, on the torus, are related by such a gauge transformation `w` and whose fluctuation fields and pending variables agree.

## References

* Core, `lem:step-term`, proof, "The identity of the step"; `def:other-terms`; `lem:boundary-covariance`(i); `lem:problem-covariance`;
  `lem:axial-representative`; `lem:action`(ii).
-/

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The boundary terms -/

section BoundaryTerm

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {π : CubeGrid n} {j : ℕ} {P : Type*} {B : BoundaryFamily N π j P}

/-- **A boundary term is invariant under a gauge transformation of the pair and of the boundary field which is `id` at the bonds of the fluctuation
fields and at the anchors** (Core, the proof of `lem:step-term`): `𝐁(X, q^w, F, h') = 𝐁(X, q, F, h)` for real arguments `(q, F, h)`, where
`h' = Ad_w h` on the bonds of the sets `𝖲_i`. The simultaneous transformation takes `(q, F, h)` to `(q^w, Ad_w F, Ad_w h)`, and
`Ad_w F = F`. -/
theorem BoundaryFamily.IsBoundaryShape.apply_gauge_eq {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)} {adm : Finset π.Idx → Set (Site n → GLN)}
    (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm) {anchors : Finset π.Idx → Finset (Site n)} (hR : B.ReadsRotatedFields G 𝒟 anchors) {X : Finset π.Idx}
    (hX : X ∈ 𝒟) {F : ScaleForms N n} {p : P} {q : PairOn N (B.support X)} {h h' : Fin j → Form1 N n} {w : Site n → GLN}
    (hq : (q, 1, h) ∈ B.domain X F p) (hq' : (q.gauge w, 1, h') ∈ B.domain X F p) (hreal : IsRealArg G q F 1 h) (hw : ∀ x, w x ∈ G.carrier)
    (hadm : w ∈ adm X) (hF : ∀ i, 1 ≤ i → i ≤ j → ∀ μ x, w x ≠ 1 → F i μ x = 0) (ha : ∀ y ∈ anchors X, w y = 1)
    (hh : ∀ (i : Fin j) μ x, (μ, x) ∈ S (i + 1) → h' i μ x = Ad (w x) (h i μ x)) :
    B X (q.gauge w) F p 1 h' = B X q F p 1 h := by
  obtain ⟨hd, hv⟩ := hB.boundary_local X hX F p (q.gauge w) 1 h' (adForms w h) fun i μ x hx ↦ hh i μ x hx.1
  have hg : (q.gauge w, w * 1, adForms w h) ∈ B.domain X F p := hB.gauge_mem X hX F p (q, 1, h) hq w hw (by rwa [mul_one])
  have hinv := hB.gauge_invariant X hX F p (q, 1, h) hq hreal w hw hg
  rw [hv, ← hinv]
  rw [mul_one] at hg ⊢
  have h1 := hR X hX F p (q.gauge w) 1 w (adForms w h) hw (hd.1 hq') (by rw [one_mul]; exact hg) (fun i h1 hi μ x _ ↦ ?_) ha
  · rw [one_mul] at h1
    exact h1.symm
  · by_cases hx : w x = 1
    · rw [hx, Ad_one]
    · rw [hF i h1 hi μ x hx, Ad, mul_zero, zero_mul]

end BoundaryTerm

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### The boundary fields of a formation -/

namespace Label.Formation

variable (P : BoundaryParams C G)

/-- **The boundary fields of a formation are defined at a configuration `𝐔`** (Core, `def:boundary-field`, `lem:boundary-covariance`(i)): for every
step of the formation, the set `𝖸` of the step contains the blocks of its layer bonds and the bonds with an end in `Ω_1` of the localised sequence,
`thm:minimiser` holds on it, and the mixed data of `𝐔` are regular with the constant `a^v_1`. These are the hypotheses of
`Label.stepBoundaryField_gauge`. -/
def IsBoundaryDefined : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → GField G C.size → Prop
  | _, _, .zero, _ => True
  | _, _, @Formation.step _ n ℓ f hk σ hLR, F =>
      IsBoundaryDefined f F ∧
        ((ℓ.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks ((ℓ.step σ hLR).boundaryRegion n) ∧
        ((ℓ.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds ((ℓ.step σ hLR).boundaryRegion n) ∧
        (∃ B₃ : ℝ, MinimalOrbit P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃) ∧
        IsRegularData P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n)
          ((ℓ.step σ hLR).boundaryData P n hk F) P.a₁v
  | _, _, .operation f _ _, F => IsBoundaryDefined f F

variable {P}

/-- **The boundary fields of a formation are covariant** (Core, `lem:boundary-covariance`(i), for every step of the formation): at a configuration at
which they are defined, `h_i(𝐔^w)(b) = Ad_{w(b₋)} h_i(𝐔)(b)` on the bonds of `𝖲_i`. -/
theorem boundaryFields_gauge [NeZero N] (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v)
    (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) (w : Site C.size → G.carrier) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {F : GField G C.size}
    (hF : f.IsBoundaryDefined P F) (i : ℕ) (μ : Fin 4) (x : Site C.size) (hx : (μ, x) ∈ f.boundaryBonds i) :
    f.boundaryFields P (F.gauge w) i μ x = Ad (w x : GLN) (f.boundaryFields P F i μ x) := by
  induction f with
  | zero => exact absurd hx (Set.notMem_empty _)
  | @step n ℓ f hk σ hLR ih =>
    obtain ⟨hf, hWL, hW, ⟨B₃, hM⟩, hV⟩ := hF
    by_cases hi : i = n + 1
    · subst hi
      rw [boundaryBonds_step_self] at hx
      rw [boundaryFields_step_self, boundaryFields_step_self]
      exact stepBoundaryField_gauge hRM hWL hW hM ha₁ ha₀ hc hV w hx
    · rw [boundaryBonds_step_of_ne f hk σ hLR hi] at hx
      rw [boundaryFields_step_of_ne f hk σ hLR _ hi, boundaryFields_step_of_ne f hk σ hLR _ hi]
      exact ih hf hx
  | operation f ρ hLR ih =>
    rw [boundaryFields_operation f ρ hLR _ i μ hx.2, boundaryFields_operation f ρ hLR _ i μ hx.2]
    exact ih hF hx.1

end Label.Formation

/-! ### The background of a label -/

namespace Label

variable {n : ℕ} (ℓ : Label C n) (hk : n < C.k)

/-- **The gauge transformations of the step are `id` near `Z_n`** (Core, the proof of `lem:step-term`): the transformation `ũ` of `T^{(0)}` which
equals `u(z)` on the block `B^n(z)` of every `z ∈ T^{(n)}`, for `u` equal to `id` outside the points `𝖯'` of the blocks of `𝖯¹ = gaugePoints 𝖯`, is
`id` at the sites within the side of a cube of `𝗋_{n+1}` of `Z_n`: the blocks lie in `𝕋 ∖ Z'^{∼5}_n`. -/
theorem side_lt_dinf_of_extendOne_ne_one (P : Finset (C.s (n + 1) hk).Idx) (u : C.offCentrePoints n hk (ℓ.gaugePoints hk P) → G.carrier)
    {x : Site C.size} (hx : C.extendOne n hk (ℓ.gaugePoints hk P) u ((C.cells n hk.le).cubeOf x) ≠ 1) {z : Site C.size} (hz : z ∈ ℓ.Z n) :
    C.M * C.R (n + 1) * C.L ^ (n + 1) < Blocks.dinf x z := by
  have hmem : (C.cells n hk.le).cubeOf x ∈ C.offCentrePoints n hk (ℓ.gaugePoints hk P) :=
    by_contra fun h ↦ hx (Scales.extendOne_apply_of_notMem u h)
  have h1 := ℓ.mem_gaugePoints_empty.1 (ℓ.gaugePoints_subset_gaugePoints_empty P (Scales.mem_offCentrePoints.1 hmem).1)
  have hU : (C.cells (n + 1) hk).IsUnion ((C.r (n + 1) hk).unionSites (enlargeIter 5 (ℓ.Zp hk))ᶜ) :=
    (isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)
  rw [parent_cubeOf (Scales.cells_side_dvd_cells hk.le hk (Nat.le_succ n))] at h1
  have hxU := (hU.mem_iff_centre x).2 h1
  have hd := (C.r (n + 1) hk).distGE_unionSites (r := 5) (X := (enlargeIter 5 (ℓ.Zp hk))ᶜ) (Y := ℓ.Zp hk)
    (fun c hc c' hc' h ↦ (mem_compl.1 hc) (mem_enlargeIter.2 ⟨c', hc', h.symm⟩)) x hxU z (ℓ.Z_subset_unionSites_Zp hk hz)
  rw [C.r_side hk] at hd
  have h0 : 1 ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := C.one_le_M_mul_R_mul_pow (n + 1)
  generalize C.M * C.R (n + 1) * C.L ^ (n + 1) = m at hd h0 ⊢
  generalize Blocks.dinf x z = d at hd ⊢
  omega

/-- The gauge transformations of the step are `id` at the sites within the distance `L^n` of `Z_n`. -/
theorem lt_dinf_of_extendOne_ne_one (P : Finset (C.s (n + 1) hk).Idx) (u : C.offCentrePoints n hk (ℓ.gaugePoints hk P) → G.carrier)
    {x : Site C.size} (hx : C.extendOne n hk (ℓ.gaugePoints hk P) u ((C.cells n hk.le).cubeOf x) ≠ 1) {z : Site C.size} (hz : z ∈ ℓ.Z n) :
    C.L ^ n < Blocks.dinf x z := by
  have h1 := ℓ.side_lt_dinf_of_extendOne_ne_one hk P u hx hz
  have hM : 1 ≤ C.M := Nat.one_le_iff_ne_zero.2 (by have := C.L_pos; simp [CubeSystem.M]; omega)
  have hR : 1 ≤ C.R (n + 1) := Nat.one_le_iff_ne_zero.2 (by have := C.L_pos; simp [CubeSystem.R]; omega)
  have h2 : C.L ^ n < C.L ^ (n + 1) := Nat.pow_lt_pow_right (by have := C.three_le_L; omega) n.lt_succ_self
  have h3 : C.L ^ (n + 1) ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  exact (h2.trans_le h3).trans h1

/-- **The gauge transformations of the step do not change the field near `Z_n`** (Core, the proof of `lem:step-term`: "unchanged by the transformations
below since those are supported beyond this neighbourhood"). -/
theorem gauge_extendOne_apply_of_mem_bondsNear (P : Finset (C.s (n + 1) hk).Idx) (u : C.offCentrePoints n hk (ℓ.gaugePoints hk P) → G.carrier)
    (V : GField G (C.cellNum n)) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsNear n ℓ.ord_le (ℓ.Z n)) :
    (V.gauge (C.extendOne n hk (ℓ.gaugePoints hk P) u)) b.1 b.2 = V b.1 b.2 := by
  have h : ∀ y : Site (C.cellNum n), (∃ x ∈ ℓ.Z n, 2 * Blocks.dinf ((C.cells n hk.le).centre y) x ≤ (C.r n hk.le).side) →
      C.extendOne n hk (ℓ.gaugePoints hk P) u y = 1 := fun y ⟨x, hx, hxy⟩ ↦ by
    by_contra hne
    rw [← (C.cells n hk.le).cubeOf_centre y] at hne
    have h1 := ℓ.side_lt_dinf_of_extendOne_ne_one hk P u hne hx
    have hs : C.M * C.R n * C.L ^ n ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := C.M_mul_R_mul_pow_le (Nat.le_succ n) hk
    rw [C.r_side] at hxy
    omega
  have h2 : C.extendOne n hk (ℓ.gaugePoints hk P) u (b.2 + unit _ b.1) = 1 := h _ hb.2
  change C.extendOne n hk (ℓ.gaugePoints hk P) u b.2 * V b.1 b.2 * (C.extendOne n hk (ℓ.gaugePoints hk P) u (b.2 + unit _ b.1))⁻¹ = V b.1 b.2
  rw [h _ hb.1, h2, one_mul, inv_one, mul_one]

variable {hk}

/-- **The background at transformed data** (Core, the proof of `lem:step-term`, "the background at `V_n^u` is `U_n^ũ`"): for data `V` of the label
regular on `W⁺`, and a gauge transformation `u` of `T^{(n)}` which is `id` at the points outside `Λ_n`, the background of the label for the data with
`V_n^u` on the layer `n` is the transform of the background for `V` by `ũ(x) = u(z)`, `x ∈ B^n(z)`. The two data agree where the problem on `W⁺`
reads them, `ũ` preserves the axial gauge, being constant on the blocks of the points of the determining set, and the minimiser in the axial gauge is
covariant (`axialMinimiser_gauge`). -/
theorem backgroundField_update_gauge [NeZero N] {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales}
    (hWL : ℓ.toDomainSeq.ContainsLayerBlocks ℓ.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v)
    (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) (V : Data G C.toScales) (u : Site (C.cellNum n) → G.carrier)
    (hu : ∀ x : Site C.size, u ((C.cells n ℓ.ord_le).cubeOf x) ≠ 1 → x ∈ ℓ.Λ n)
    (hV : 1 ≤ n → IsRegularData P.hr ℓ.toDomainSeq ℓ.supportPlus V P.a₁v)
    (hV' : 1 ≤ n → IsRegularData P.hr ℓ.toDomainSeq ℓ.supportPlus (Function.update V n ((V n).gauge u)) P.a₁v) :
    ℓ.backgroundField P 𝔱 (Function.update V n ((V n).gauge u)) =
      (ℓ.backgroundField P 𝔱 V).gauge fun x ↦ u ((C.cells n ℓ.ord_le).cubeOf x) := by
  set w : Site C.size → G.carrier := fun x ↦ u ((C.cells n ℓ.ord_le).cubeOf x) with hw
  -- the values of `ũ` at the points of `T^{(n)}`
  have hwn : ∀ y, w ((C.cells n ℓ.ord_le).centre y) = u y := fun y ↦ congrArg u (cubeOf_centre (g := C.cells n ℓ.ord_le) y)
  have hn' : Function.update V n ((V n).gauge u) n = V.gauge w n := by
    rw [Function.update_self, Data.gauge_apply_of_le _ _ ℓ.ord_le]
    exact congrArg _ (funext fun y ↦ (hwn y).symm)
  rcases eq_or_ne n 0 with h0 | h0
  · subst h0
    rw [backgroundField_of_ord_eq_zero P 𝔱 rfl, backgroundField_of_ord_eq_zero P 𝔱 rfl, ← Data.background_gauge, Data.background, hn',
      Data.background]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 h0
  -- the two data agree where the problem on `W⁺` reads them
  have hEq : Data.EqOnProblem ℓ.toDomainSeq ℓ.supportPlus (Function.update V n ((V n).gauge u)) (V.gauge w) := by
    refine ⟨⟨fun j hj b hb _ _ ↦ ?_⟩, fun b hb ↦ ?_⟩
    · rcases lt_trichotomy j n with hjn | rfl | hjn
      · obtain ⟨-, h1, h2⟩ := (DomainSeq.mem_layerBonds _).1 hb
        have hone : ∀ y, y ∉ ℓ.toDomainSeq.Ω (j + 1) → w y = 1 := fun y hy ↦
          by_contra fun h ↦ hy (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt hjn) (ℓ.Λ_subset_Ω n (hu y h)))
        rw [Function.update_of_ne hjn.ne, Data.gauge_apply_of_le _ _ hj]
        exact ((congrArg₂ (fun a a' ↦ a * V j b.1 b.2 * a'⁻¹) (hone _ h1) (hone _ h2)).trans (by rw [one_mul, inv_one, mul_one])).symm
      · exact congrFun (congrFun hn' b.1) b.2
      · exfalso
        have h1 : ℓ.toDomainSeq.Ω j = ∅ := ℓ.Ω_of_lt j hjn
        rcases ((DomainSeq.mem_layerBonds _).1 hb).1 with h | h <;> exact notMem_empty _ (h1 ▸ h)
    · have hone : ∀ y, y ∉ ℓ.toDomainSeq.Ω 1 → w y = 1 := fun y hy ↦
        by_contra fun h ↦ hy (ℓ.toDomainSeq.Ω_anti hn1 (ℓ.Λ_subset_Ω n (hu y h)))
      have hb' := mt (ℓ.containsΩOneBonds_supportPlus b) hb
      rw [not_or] at hb'
      rw [Data.background_gauge, GField.gauge, hone _ hb'.1, hone _ hb'.2, one_mul, inv_one, mul_one, Data.background, Data.background,
        Function.update_of_ne h0.symm]
  -- `ũ` preserves the axial gauge
  have hax : ∀ F : GField G C.size, ℓ.toDomainSeq.IsAxialGauge 𝔱 P.hr F → ℓ.toDomainSeq.IsAxialGauge 𝔱 P.hr (F.gauge w) := fun F hF ↦ by
    refine hF.gauge fun x m hm ↦ congrArg u ?_
    have hmn : m + 1 ≤ n := by
      by_contra h
      have hm1 : x ∈ ℓ.toDomainSeq.Ω (m + 1) :=
        (ℓ.toDomainSeq.mem_toDomSeq_Ω).1 ((ℓ.toDomainSeq.toDomSeq.mem_iff x (m + 1)).2 hm)
      have h1 : ℓ.toDomainSeq.Ω (m + 1) = ∅ := ℓ.Ω_of_lt _ (by omega)
      exact notMem_empty _ (h1 ▸ hm1)
    exact (Scales.cubeOf_centre_cubeOf _ ℓ.ord_le hmn x).trans (Scales.cubeOf_centre_cubeOf _ ℓ.ord_le (Nat.le_of_succ_le hmn) x).symm
  rw [backgroundField_eq, backgroundField_eq, background_eq_axialMinimiser h0 hWL H ha₁ ha₀ hc, background_eq_axialMinimiser h0 hWL H ha₁ ha₀ hc,
    axialMinimiser_congr (iff_of_true (hV' hn1) ((isRegularData_gauge_iff _ _ _ _ _ _).2 (hV hn1))) hEq,
    axialMinimiser_gauge C.two_mul_L_le_mul_pow_eM hWL ℓ.containsΩOneBonds_supportPlus H ha₁ (hV hn1) w hax,
    SupportField.extend_congr_background hEq.background, Data.background_gauge, SupportField.extend_gauge]

end Label

/-! ### The exponent -/

namespace CoreTerm

open DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {S : DensitySpaces N C}

/-- **The exponent of a term of a density is gauge invariant** (Core, the proof of `lem:step-term`, "The identity of the step"): let `x`, `x'` be
fields of the term with the same fluctuation fields and pending variables, whose backgrounds on the torus are related by a gauge transformation `w`
which is `id` within the distance `L^n` of `Z_n`, and let the boundary fields at `x'` be those at `x` transformed by `w` on the bonds `𝖲_i`. Then the
exponents at `x` and `x'` are equal. The action is invariant (`weightedAction_gauge`), the regular terms and the `𝐑`-terms are invariant at the pairs of
their domains, and the boundary and relic terms by `BoundaryFamily.IsBoundaryShape.apply_gauge_eq`. -/
theorem IsDensityTerm.exponent_eq_of_gauge (ht : t.IsDensityTerm c D S)
    (hE : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.E j hj).IsRegular G (S.regularPairs c j hj) c.E₀ c.κ)
    (hEc : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.Ec j hj).IsRegularAlong G (S.derivedOver j hj) (c.Ec j) c.κ)
    {x x' : t.Field} (hx : x ∈ t.history) (hx0 : t.testFunction c x ≠ 0) (hx' : x' ∈ t.history) (hx0' : t.testFunction c x' ≠ 0)
    (hfl : t.fluct x' = t.fluct x) (hp : t.pending x' = t.pending x) (w : Site C.size → G.carrier)
    (hwZ : ∀ y, w y ≠ 1 → ∀ z ∈ t.label.Z n, C.L ^ n < Blocks.dinf y z) (hU : t.backgroundField x' = (t.backgroundField x).gauge w)
    (hbd : ∀ i μ y, (μ, y) ∈ t.formation.boundaryBonds i → t.boundaryField x' i μ y = Ad (w y : GLN) (t.boundaryField x i μ y)) :
    t.exponent c D x' = t.exponent c D x := by
  classical
  have hB := ht.backgroundIn x hx hx0
  have hB' := ht.backgroundIn x' hx' hx0'
  have hcfg : t.backgroundConfig x' = (t.backgroundConfig x).gauge fun y ↦ (w y : GLN) := by
    rw [backgroundConfig_eq, hU, backgroundConfig_eq, GField.toConfig_gauge]
  have hact : ∀ v : Site C.size → ℝ, weightedAction v (t.backgroundConfig x') = weightedAction v (t.backgroundConfig x) := fun v ↦ by
    rw [hcfg, weightedAction_gauge]
  have hwG : ∀ y, (w y : GLN) ∈ G.carrier := fun y ↦ (w y).2
  have hw1 : ∀ y, (w y : GLN) ≠ 1 → w y ≠ 1 := fun y h h' ↦ h (by rw [h', OneMemClass.coe_one])
  have hpair : ∀ X : Finset (Site C.size), PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG X (t.backgroundConfig x') =
      (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG X (t.backgroundConfig x)).gauge fun y ↦ (w y : GLN) := fun X ↦ by
    rw [hcfg, PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ hwG]
  have hself : ∀ y ∈ t.label.Z n, (w y : GLN) = 1 := fun y hy ↦ by
    by_contra h
    have := hwZ y (hw1 y h) y hy
    rw [Blocks.dinf_self] at this
    exact absurd this (Nat.not_lt_zero _)
  have hF : ∀ i, 1 ≤ i → i ≤ n → ∀ μ y, (w y : GLN) ≠ 1 → t.fluct x i μ y = 0 := fun i h1 hi μ y hy ↦ by
    refine ht.fluct_eq_zero x hx i h1 hi μ y (by_contra fun hΛ ↦ hy (hself y (t.label.Z_mono hi (mem_compl.2 hΛ)))) (by_contra fun hΛ ↦ ?_)
    exact absurd (hwZ y (hw1 y hy) _ (t.label.Z_mono hi (mem_compl.2 hΛ))) (not_lt.2 ((RetainedSmallField.dinf_add_nsmul_unit_le y _ μ).trans
      (Nat.pow_le_pow_right C.L_pos ((Nat.sub_le i 1).trans hi))))
  have hanc : ∀ r ∈ t.label.relics, ∀ y ∈ C.relicAnchors r, (w y : GLN) = 1 := fun r hr y hy ↦ by
    by_contra h
    rw [CubeSystem.relicAnchors, dite_eq_left (t.label.relic_scale_le_k hr), mem_filter] at hy
    obtain ⟨-, -, z, hz, hyz⟩ := hy
    have hzZ : z ∈ t.label.Z n := t.label.Z_mono (t.label.relic_scale r hr).2
      (mem_compl.2 fun hΛ ↦ Finset.disjoint_left.1 (t.label.relic_disjoint_Λ r hr) hz hΛ)
    exact absurd (hwZ y (hw1 y h) z hzZ) (not_lt.2 (hyz.trans (Nat.pow_le_pow_right C.L_pos (t.label.relic_scale r hr).2)))
  have hreal : ∀ {X : Finset (Site C.size)}, (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG X (t.backgroundConfig x)).IsReal G :=
    PairOn.isReal_ofCurrent c.hG (Complex.ofReal_im _) (t.isGField_backgroundConfig x)
  have harg : ∀ {X : Finset (Site C.size)} {j : ℕ}, BoundaryFamily.IsRealArg G (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG X (t.backgroundConfig x)) (t.fluct x) 1
      (fun i : Fin j ↦ t.boundaryField x (i + 1)) :=
    ⟨hreal, ht.fluct_mem x hx, fun _ ↦ G.carrier.one_mem, fun i ↦ ht.boundaryField_mem x hx (i + 1)⟩
  have hreg : t.action.regularPart D t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x') =
      t.action.regularPart D t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x) := by
    unfold TermAction.regularPart
    refine sum_congr rfl fun j _ ↦ ?_
    have h1 : 1 ≤ (j : ℕ) + 1 := Nat.le_add_left _ _
    have hs : ∀ z, (D.E (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0 : ℂ) c.hG (t.label.Λ (j + 1)) (t.backgroundConfig x') z =
        (D.E (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0 : ℂ) c.hG (t.label.Λ (j + 1)) (t.backgroundConfig x) z := fun z ↦ by
      refine sum_congr rfl fun X hX ↦ ?_
      obtain ⟨hXd, hzX, hXΛ⟩ := mem_filter.1 hX
      rw [hpair]
      exact (hE _ _ h1 j.2).gauge_invariant X hXd z hzX _ (hB.regular j X hXd hXΛ _ (Set.mem_insert _ _)).1 _ hwG
    have hsc : ∀ z, (D.Ec (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0 : ℂ) c.hG (t.label.Λ (j + 1)) (t.backgroundConfig x') z =
        (D.Ec (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0 : ℂ) c.hG (t.label.Λ (j + 1)) (t.backgroundConfig x) z := fun z ↦ by
      refine sum_congr rfl fun X hX ↦ ?_
      obtain ⟨hXd, hzX, hXΛ⟩ := mem_filter.1 hX
      have h2 := (hB'.regular j X hXd hXΛ _ (Set.mem_insert _ _)).2
      rw [hpair] at h2 ⊢
      exact (hEc _ _ h1 j.2).gauge_invariant X hXd z hzX _ (hB.regular j X hXd hXΛ _ (Set.mem_insert _ _)).2 hreal _ hwG h2
    simp only [hs, hsc, hact]
  have hrP : t.action.rPart t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x') =
      t.action.rPart t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x) := by
    unfold TermAction.rPart
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun X hX ↦ congrArg (· - _) ?_
    rw [hpair]
    exact (ht.rTerm j).gauge_invariant X (mem_filter.1 hX).1 _ (hB.rTerm j X hX _ (Set.mem_insert _ _)) hreal _ hwG
  have hbP : t.action.boundaryPart t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x') (t.fluct x) (t.pending x) (t.boundaryField x') =
      t.action.boundaryPart t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x) (t.fluct x) (t.pending x) (t.boundaryField x) := by
    unfold TermAction.boundaryPart
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun X hX ↦ ?_
    obtain ⟨ρ, hρ, hρ', -⟩ := ht.boundary j
    have hd := hB'.boundary j X hX
    rw [hpair, hfl, hp] at hd
    rw [hpair]
    refine hρ.toIsBoundaryShape.apply_gauge_eq (ht.boundary_rotated j) hX (hB.boundary j X hX) hd harg hwG
      (fun i hi y hy ↦ by
        beta_reduce
        rw [hanc i (mem_filter.1 hi).1 y hy]
        exact hρ' X hX _ _ _ (hB.boundary j X hX) i hi y hy)
      (fun i h1 hi ↦ hF i h1 (hi.trans j.2)) (fun y hy ↦ ?_) fun i μ y hy ↦ hbd _ μ y hy
    obtain ⟨r, hr, hyr⟩ := mem_biUnion.1 hy
    exact hanc r (mem_filter.1 hr).1 y hyr
  have hcP : t.action.relicPart t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x') (t.fluct x) (t.pending x) (t.boundaryField x') =
      t.action.relicPart t.label (C.spacing 0 : ℂ) c.hG (t.backgroundConfig x) (t.fluct x) (t.pending x) (t.boundaryField x) := by
    unfold TermAction.relicPart
    refine sum_congr rfl fun r _ ↦ ?_
    obtain ⟨ρ, hρ, -⟩ := ht.relic r.1 r.2
    have hd := hB'.relic r.1 r.2
    rw [hpair, hfl, hp] at hd
    rw [hpair]
    refine hρ.toIsBoundaryShape.apply_gauge_eq (ht.relic_rotated r.1 r.2) (Set.mem_singleton _) (hB.relic r.1 r.2) hd harg hwG ?_
      (fun i h1 hi ↦ hF i h1 (hi.trans (t.label.relic_scale r.1 r.2).2)) (hanc r.1 r.2) fun i μ y hy ↦ hbd _ μ y hy
    by_cases hP : (t.relicTerm r.1 r.2).term.PendingFree {(t.relicTerm r.1 r.2).cube}
    · exact Or.inl hP
    · refine Or.inr fun y hy ↦ ?_
      beta_reduce
      rw [hanc r.1 r.2 y hy]
      exact hρ.anchor_rotation hP _ _ _ (hB.relic r.1 r.2) y hy
  rw [exponent, exponent, TermAction.eval, TermAction.eval, hfl, hp, hact, hreg, hrP, hbP, hcP]

/-- **The factor `Φ` of a term of a density is invariant under the gauge transformations of the step** (Core, the proof of `lem:step-term`, "The
identity of the step"), for a term with the axial background. The hypotheses are those of the uniqueness of the background (`thm:minimiser` on `W⁺`,
the regularity of the data, `prop:history-regular`(i), at the orders `n ≥ 1`), and that the boundary fields are defined at the background.

For almost every `V_n` and almost every `u`, the fields of the term with `V_n` and `V_n^u` both lie in the history set where `χ_n(Ω_n)` does not
vanish: `χ_n(Ω_n)` is invariant, the product of the Haar measures is invariant under the action of `u`, and almost every field at which `χ_n(Ω_n)` does
not vanish lies in the history set (`IsDensityTerm.ae_history`). There the exponents agree
(`IsDensityTerm.exponent_eq_of_gauge`). The weight of the term (`CoreTerm.weight`) is `1`: the
densities of the measures `τ_X` are those of the component form, which the transformations do not
change (`totalWeight_congr`). -/
theorem IsDensityTerm.isStepGaugeInvariant (ht : t.IsDensityTerm c D S)
    (hE : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.E j hj).IsRegular G (S.regularPairs c j hj) c.E₀ c.κ)
    (hEc : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.Ec j hj).IsRegularAlong G (S.derivedOver j hj) (c.Ec j) c.κ)
    {f : t.ComponentForm} (hf : f.StateLocal) {𝔱 : TransportRule G C.toScales} (hax : t.HasAxialBackground c 𝔱)
    (hw1 : t.weight = 1) (hWL : t.label.toDomainSeq.ContainsLayerBlocks
        t.label.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v B₃) (hreg : 1 ≤ n → t.DataRegular c c.a₁v)
    (hbd : ∀ x ∈ t.history, t.testFunction c x ≠ 0 → t.formation.IsBoundaryDefined c.boundaryParams (t.backgroundField x)) (hk : n < C.k) :
    f.IsStepGaugeInvariant c hk := by
  have hRM : 2 * C.L ≤ 27 * C.L ^ c.eMc := by
    have h1 : C.L * 1 * 1 ≤ C.L * c.minimiser.R₂ * c.minimiser.M₁ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ c.minimiser.R₂_pos) c.minimiser.M₁_pos
    have h2 := h1.trans c.L_mul_R₂_mul_M₁_le
    omega
  -- almost every point of almost every fibre at which `χ_n(Ω_n)` does not vanish lies in the history set
  refine (f.ae_ae_fibrePoint ht.ae_history).mono fun φ hφ P ↦ ?_
  replace hφ := hφ.mono fun Vj h h1 h2 ↦ h h1 (by rw [hw1]; exact one_ne_zero) h2
  have hms : MeasurableSet {Vj | f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) ≠ 0 → t.testFunction c (f.fibrePoint φ Vj) ≠ 0 → f.fibrePoint φ Vj ∈ t.history} := by
    have h1 := f.measurable_fibrePoint_right φ (t.measurable_testFunction c (measurableSet_singleton 0).compl)
    have h2 : MeasurableSet {Vj | f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) ≠ 0} :=
      (f.measurable_splitWeight.comp (measurable_prodMk_right (y := φ))) (measurableSet_singleton 0).compl
    exact (h2.compl.union (h1.compl.union (f.measurable_fibrePoint_right φ t.measurableSet_history))).congr
      (Set.ext fun Vj ↦ (or_congr Iff.rfl imp_iff_not_or.symm).trans imp_iff_not_or.symm)
  have hact : Measurable fun q : (t.haarBonds → G.carrier) × (C.offCentrePoints n hk (t.label.gaugePoints hk P) → G.carrier) ↦
      GaugeTransform.ofFun (C.extendOne n hk (t.label.gaugePoints hk P) q.2) • q.1 :=
    ((GaugeTransform.measurable_ofFun.comp (Scales.measurable_extendOne _)).comp measurable_snd).smul measurable_fst
  have hφu : ∀ᵐ Vj ∂(Measure.pi fun _ : t.haarBonds ↦ haar G),
      ∀ᵐ u ∂(Measure.pi fun _ : C.offCentrePoints n hk (t.label.gaugePoints hk P) ↦ haar G),
        f.totalWeight φ (GField.glue t.haarBonds (GaugeTransform.ofFun (C.extendOne n hk (t.label.gaugePoints hk P) u) • Vj) (f.rest φ)) ≠ 0 →
        t.testFunction c (f.fibrePoint φ (GaugeTransform.ofFun (C.extendOne n hk (t.label.gaugePoints hk P) u) • Vj)) ≠ 0 →
          f.fibrePoint φ (GaugeTransform.ofFun (C.extendOne n hk (t.label.gaugePoints hk P) u) • Vj) ∈ t.history :=
    (Measure.ae_ae_comm (hact hms)).2 (.of_forall fun u ↦
    (measurePreserving_smul_bonds t.haarBonds (GaugeTransform.ofFun (C.extendOne n hk (t.label.gaugePoints hk P) u))).quasiMeasurePreserving.ae hφ)
  filter_upwards [hφ, hφu] with Vj hVj hVju
  filter_upwards [hVju] with u hVu
  set e := C.extendOne n hk (t.label.gaugePoints hk P) u with he
  have hgl : (GField.glue t.haarBonds Vj (f.rest φ)).gauge e = GField.glue t.haarBonds (GaugeTransform.ofFun e • Vj) (f.rest φ) :=
    (GField.glue_smul (Scales.ofFun_extendOne_mem_trivialOff _ u) (t.label.containsBondsAt_haarBonds hk P) Vj (f.rest φ)).symm
  have htest : t.testFunction c (f.fibrePoint φ (GaugeTransform.ofFun e • Vj)) = t.testFunction c (f.fibrePoint φ Vj) := by
    rw [CoreTerm.testFunction, CoreTerm.testFunction, toBlock_fibrePoint, toBlock_fibrePoint, ← hgl, HistoryTests.labelTest_gauge]
  change f.fibreReducedIntegrand c φ ((GField.glue t.haarBonds Vj (f.rest φ)).gauge e) = _
  rw [ht.fibreReducedIntegrand_eq f]
  rw [hgl, fibreExpExponent_glue, fibreExpExponent_glue]
  -- the densities of the components are unchanged
  have hwt : f.totalWeight φ (GField.glue t.haarBonds (GaugeTransform.ofFun e • Vj) (f.rest φ)) =
      f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) := by
    rw [← hgl]
    exact f.totalWeight_congr φ fun b hb ↦ t.label.gauge_extendOne_apply_of_mem_bondsNear hk P u _ hb
  rw [hwt]
  rcases eq_or_ne (f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ))) 0 with h00 | h00
  · rw [h00, zero_smul, zero_smul]
  replace hVj := hVj h00
  replace hVu := hVu (hwt.trans_ne h00)
  congr 1
  by_cases h0 : t.testFunction c (f.fibrePoint φ Vj) = 0
  · rw [expExponent_of_testFunction_eq_zero h0, expExponent_of_testFunction_eq_zero (htest.trans h0)]
  have h0' := htest.trans_ne h0
  have hx := hVj h0
  have hx' := hVu h0'
  -- the data of the two fields
  have hdata : t.data (f.fibrePoint φ (GaugeTransform.ofFun e • Vj)) =
      Function.update (t.data (f.fibrePoint φ Vj)) n ((t.data (f.fibrePoint φ Vj) n).gauge e) := by
    rw [hf.data_fibrePoint, hf.data_fibrePoint, Function.update_self, Function.update_idem, hgl]
  have hfar : ∀ y, e ((C.cells n hk.le).cubeOf y) ≠ 1 → ∀ z ∈ t.label.Z n, C.L ^ n < Blocks.dinf y z := fun y hy z hz ↦
    t.label.lt_dinf_of_extendOne_ne_one hk P u hy hz
  have hU : t.backgroundField (f.fibrePoint φ (GaugeTransform.ofFun e • Vj)) =
      (t.backgroundField (f.fibrePoint φ Vj)).gauge fun y ↦ e ((C.cells n hk.le).cubeOf y) := by
    rw [hax.backgroundField_eq ht, hax.backgroundField_eq ht, hdata]
    refine t.label.backgroundField_update_gauge hWL H c.minimiser.a₁v_pos.le c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst _ e
      (fun y hy ↦ by_contra fun hΛ ↦ ?_) (fun hn ↦ hreg hn _ hx h0) fun hn ↦ hdata ▸ hreg hn _ hx' h0'
    have h1 := hfar y hy y (mem_compl.2 hΛ)
    rw [Blocks.dinf_self] at h1
    exact Nat.not_lt_zero _ h1
  rw [expExponent_of_mem hx h0, expExponent_of_mem hx' h0']
  simp only [hw1, Pi.one_apply, NNReal.coe_one, Complex.ofReal_one, one_mul]
  refine congrArg Complex.exp (ht.exponent_eq_of_gauge hE hEc hx h0 hx' h0' (hf.fluct_fibrePoint φ _ _) (hf.pending_fibrePoint φ _ _) _ hfar hU
    fun i μ y hy ↦ ?_)
  rw [ht.boundaryField_eq, ht.boundaryField_eq, hU]
  exact t.formation.boundaryFields_gauge hRM c.minimiser.a₁v_pos.le c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst _ (hbd _ hx h0) i μ y hy

end CoreTerm

end WilsonLoop

end CoreLean
