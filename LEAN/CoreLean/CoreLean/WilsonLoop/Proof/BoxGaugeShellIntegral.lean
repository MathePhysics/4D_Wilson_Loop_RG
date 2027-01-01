module

public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Proof.BoxFluctuationShell
public import CoreLean.WilsonLoop.Proof.ConditionalBoxHaarShell

/-!
# The logarithmic shell of the box fluctuation field in the tree gauge

In the proof of Supplement `eq:excess-tests` the volume estimate of the box conditions on the
external field and the tree bonds: the nontree translations to the data `V'` in the tree gauge
of Core `def:box-fluctuation`(iv) preserve Haar measure. This file bounds the integral of a
weight which lives where the fluctuation field `B'` of Core `def:box-fluctuation`(i) lies in a
shell `δ ≤ ‖B'(b)‖ ≤ δ + η` at some nontree bond `b` of `𝐁₀`.

## Main statements

* `Label.lintegral_pi_boxFluctuation_shell_le`: the bound for data parametrised by a product of
  probability measures, Haar on the marked coordinates, and a reference which may depend on the
  unmarked ones.
* `Label.IsSmallOld.lintegral_boxFluctuation_shell_le`: product Haar measure, a fixed reference
  and marked nontree bonds of `𝐁₀`.
* `Label.IsSmallOld.lintegral_pi_boxFluctuation_shell_le_ncard`: the bonds of a finite set `E`
  as coordinates, the data being fixed elsewhere. The loss is the number of nontree bonds of
  `𝐁₀`.
* `Label.IsSmallOld.lintegral_pi_le_of_boxFluctuationTest_change`: the case of a weight which
  lives where the sharp box test passes in run B and fails in run A.
* `Label.IsSmallOld.boxReferenceData_ofBond_updateFinset`: the reference data of the box stay
  fixed when no coordinate is an outer bond of the scale `n`, where `U^r_0` is defined at `V`.

## Implementation notes

The link at a bond `b` from `y` to `y + e_μ` in the tree gauge, divided by the reference, is
`u(y) V(b) (u(y + e_μ)⁻¹ V₀(b)⁻¹)`. The gauge `u` reads the data on the tree only
(`Label.dependsOnBonds_boxTreeGauge`), so the two outer factors are functions of the unmarked
coordinates, as `GaugeGroup.LieSpace.lintegral_pi_le_of_dependsOn_log_shell` requires. The tree
coordinates may have any law, for instance the Dirac masses of `Measure.piDiracOn`.

## References

* Supplement, the proof of `eq:excess-tests`, for `prop:two-run-density-operation` and
  `prop:two-run-stopping`.
* Core, `def:box-background`(iii), `def:box-fluctuation`, `lem:reduced-regions`, `lem:logarithm`,
  `lem:haar-density`.
-/

public section

open Function MeasureTheory Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open GaugeGroup LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Parametrised

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (R : SignedPerm (Fin 4))
  {ι : Type*} [Fintype ι] (S : Finset ι) (b : ι → C.Bond) (W : (ι → G.carrier) → Data G C.toScales)
  (w : (ι → G.carrier) → ℝ≥0∞) (r δ η a : ℝ)

/-- **The shell of the box fluctuation field in the tree gauge** (Supplement, the proof of
`eq:excess-tests`; Core, `def:box-fluctuation`(i), (iv)). The data `W z` are parametrised by a
product of probability measures which are Haar measure on the coordinates of `S`. A coordinate
`i ∈ S` is the link of `W z` at the bond `b i`, and the reference data `V₀ z` and the links of
`W z` on the tree `T^r_0` read only the coordinates outside `S`. Suppose that wherever the
measurable weight `w` is nonzero it is at most one and at some `b i`, `i ∈ S`, the data in the
tree gauge deviate from the reference by at most the logarithm radius `r`, with fluctuation field
of norm in `[δ, δ + η]`. Then the integral of `w` is at most the one-bond bound per coordinate of
`S`. The shell condition is assumed here (expected from the displacement of the sharp test in the
proof of `eq:excess-tests`). In the box applications below the marked bonds `b i` lie in
`IsSmallOld.boxNontreeBonds`. -/
theorem lintegral_pi_boxFluctuation_shell_le
    (μ : ι → Measure G.carrier) [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i ∈ S, μ i = haar G)
    (V₀ : (ι → G.carrier) → Data G C.toScales)
    (hr : G.IsLogRadius r) (hδ : 0 < δ) (hη : 0 ≤ η) (hle : δ + η ≤ a) (ha : a < Real.log 2)
    (hw : Measurable w) (hb : ∀ i ∈ S, (b i).1 ≤ C.k)
    (hcoord : ∀ z, ∀ i ∈ S, (W z).toBond (b i) = z i)
    (hV₀ : DependsOn V₀ (S : Set ι)ᶜ)
    (htree : ∀ z z' : ι → G.carrier, Set.EqOn z z' (S : Set ι)ᶜ →
      Set.EqOn (W z).toBond (W z').toBond (C.bondSet (ℓ.boxTree P X R)))
    (hshell : ∀ z, w z ≠ 0 → w z ≤ 1 ∧ ∃ i ∈ S,
      bondDeviation (ℓ.boxGaugedData P X R (V₀ z) (W z) (b i).1) (V₀ z (b i).1) (b i).2 ≤
        ENNReal.ofReal r ∧
      ‖ℓ.boxFluctuation P X R (V₀ z) (W z) (b i).1 (b i).2‖ ∈ Set.Icc δ (δ + η)) :
    ∫⁻ z, w z ∂(Measure.pi μ) ≤
      ENNReal.ofReal ((S.card : ℝ) * haarDensitySup hG a *
        (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) * volume.real (opClosedBall hG a)) := by
  -- the gauge at the two ends of a bond, and the reference
  let g (z : ι → G.carrier) := ℓ.boxTreeGauge P X R (V₀ z, W z)
  let u (z : ι → G.carrier) (i : ι) : G.carrier :=
    if h : (b i).1 ≤ C.k then g z ((C.cells _ h).centre (b i).2.2) else 1
  let v (z : ι → G.carrier) (i : ι) : G.carrier :=
    if h : (b i).1 ≤ C.k then
      (g z ((C.cells _ h).centre ((b i).2.2 + unit _ (b i).2.1)))⁻¹ * ((V₀ z).toBond (b i))⁻¹
    else 1
  have hg : DependsOn g (S : Set ι)ᶜ := fun z z' h ↦ by
    simp only [g, hV₀ h]
    exact dependsOnBonds_boxTreeGauge (V₀ z') (htree z z' h)
  have hlink (z) (i) (hi : i ∈ S) :
      ℓ.boxGaugedData P X R (V₀ z) (W z) (b i).1 (b i).2.1 (b i).2.2 *
        (V₀ z (b i).1 (b i).2.1 (b i).2.2)⁻¹ = u z i * z i * v z i := by
    rw [← Data.toBond_apply (ℓ.boxGaugedData P X R (V₀ z) (W z)), boxGaugedData_def,
      Data.toBond_gauge_of_le _ _ (hb i hi), ← hcoord z i hi]
    simp only [u, v, g, dite_eq_left (hb i hi), GField.gauge, Data.toBond_apply, mul_assoc]
    rfl
  refine lintegral_pi_le_of_dependsOn_log_shell hG S μ hμ u v r δ η a w hr hδ hη hle ha hw
    (fun z z' h ↦ ?_) (fun z z' h ↦ ?_) fun z hz ↦ ?_
  · simp only [u, hg h]
  · simp only [v, hg h, hV₀ h]
  · obtain ⟨hle_one, i, hi, hdev, hlog⟩ := hshell z hz
    rw [bondDeviation_le_ofReal_iff hr.pos.le, hlink z i hi] at hdev
    rw [boxFluctuation, norm_bondLog_eq_norm_logM, hlink z i hi] at hlog
    exact ⟨hle_one, i, hi, hdev, hlog⟩

end Parametrised

namespace IsSmallOld

section Operation

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4))

/-- The bonds of `𝐁₀` off the tree `T^r_0` (Core, `def:box-fluctuation`(i), (iii)).
These are the Haar coordinates left after conditioning on the exterior field and the tree
bonds in the proof of Supplement `eq:excess-tests`. -/
noncomputable def boxNontreeBonds : Set C.Bond :=
  C.bondSet (hX.boxBonds hL) \ C.bondSet (ℓ.boxTree P X R)

@[simp]
theorem mem_boxNontreeBonds {b : C.Bond} :
    b ∈ hX.boxNontreeBonds hL R ↔
      b ∈ C.bondSet (hX.boxBonds hL) ∧ b ∉ C.bondSet (ℓ.boxTree P X R) :=
  Set.mem_sdiff b

theorem boxNontreeBonds_subset :
    hX.boxNontreeBonds hL R ⊆ C.bondSet (hX.boxBonds hL) :=
  Set.sdiff_subset

/-- **The shell of the box fluctuation field under product Haar measure** (Supplement, the proof
of `eq:excess-tests`; Core, `def:box-fluctuation`(i), (iv)):
`Label.lintegral_pi_boxFluctuation_shell_le` for Haar measure on every coordinate, fixed reference
data `V₀`, and marked coordinates which are links at bonds of `𝐁₀` off the tree `T^r_0`. The links
on the tree may depend on the unmarked coordinates. The shell condition is assumed here, as
there. -/
theorem lintegral_boxFluctuation_shell_le (V₀ : Data G C.toScales)
    {ι : Type*} [Fintype ι] (S : Finset ι) (b : ι → C.Bond)
    (W : (ι → G.carrier) → Data G C.toScales) (w : (ι → G.carrier) → ℝ≥0∞) (r δ η a : ℝ)
    (hr : G.IsLogRadius r) (hδ : 0 < δ) (hη : 0 ≤ η) (hle : δ + η ≤ a) (ha : a < Real.log 2)
    (hw : Measurable w)
    (hb : ∀ i ∈ S, b i ∈ hX.boxNontreeBonds hL R)
    (hcoord : ∀ z, ∀ i ∈ S, (W z).toBond (b i) = z i)
    (htree : ∀ z z' : ι → G.carrier, Set.EqOn z z' (S : Set ι)ᶜ →
      Set.EqOn (W z).toBond (W z').toBond (C.bondSet (ℓ.boxTree P X R)))
    (hshell : ∀ z, w z ≠ 0 → w z ≤ 1 ∧ ∃ i ∈ S,
      bondDeviation (ℓ.boxGaugedData P X R V₀ (W z) (b i).1) (V₀ (b i).1) (b i).2 ≤
        ENNReal.ofReal r ∧
      ‖ℓ.boxFluctuation P X R V₀ (W z) (b i).1 (b i).2‖ ∈ Set.Icc δ (δ + η)) :
    ∫⁻ z, w z ∂(Measure.pi fun _ ↦ haar G) ≤
      ENNReal.ofReal ((S.card : ℝ) * haarDensitySup hG a *
        (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) * volume.real (opClosedBall hG a)) :=
  lintegral_pi_boxFluctuation_shell_le hG R S b W w r δ η a (fun _ ↦ haar G) (fun _ _ ↦ rfl)
    (fun _ ↦ V₀) hr hδ hη hle ha hw (fun i hi ↦ (hX.boxNontreeBonds_subset hL R (hb i hi)).1)
    hcoord (fun _ _ _ ↦ rfl) htree hshell

/-- **The shell of the box fluctuation field, with the bonds of a finite set `E` as coordinates**
(Supplement, the proof of `eq:excess-tests`; Core, `def:box-fluctuation`(i), (iv)). The data are
`z` on the bonds of `E` and the fixed data `V` elsewhere; `E` contains the nontree bonds of `𝐁₀`,
which carry Haar measure, and the other bonds of `E` may have any probability laws (Haar measure
or Dirac masses on the tree). The reference data may depend on `z` outside the nontree bonds of
`𝐁₀`. The weight is at most one and lives where the fluctuation field has norm in `[δ, δ + η]`
and the deviation is at most `r` at a nontree bond of `𝐁₀`; this is assumed here (expected from
the displacement of the sharp test). The loss is the number of nontree bonds of `𝐁₀`, whatever
`E`. -/
theorem lintegral_pi_boxFluctuation_shell_le_ncard (E : Finset C.Bond)
    (hE : hX.boxNontreeBonds hL R ⊆ E)
    (μ : E → Measure G.carrier) [∀ e, IsProbabilityMeasure (μ e)]
    (hμ : ∀ e : E, e.1 ∈ hX.boxNontreeBonds hL R → μ e = haar G)
    (V : Data G C.toScales) (V₀ : (E → G.carrier) → Data G C.toScales)
    (hV₀ : DependsOn V₀ {e : E | e.1 ∉ hX.boxNontreeBonds hL R})
    (w : (E → G.carrier) → ℝ≥0∞) (r δ η a : ℝ)
    (hr : G.IsLogRadius r) (hδ : 0 < δ) (hη : 0 ≤ η) (hle : δ + η ≤ a) (ha : a < Real.log 2)
    (hw : Measurable w)
    (hshell : ∀ z, w z ≠ 0 → w z ≤ 1 ∧
      ∃ i, ∃ hi : i ≤ C.k, ∃ b ∈ hX.boxBonds hL i hi, b ∉ ℓ.boxTree P X R i hi ∧
        bondDeviation (ℓ.boxGaugedData P X R (V₀ z) (Data.ofBond (updateFinset V.toBond E z)) i)
          (V₀ z i) b ≤ ENNReal.ofReal r ∧
        ‖ℓ.boxFluctuation P X R (V₀ z) (Data.ofBond (updateFinset V.toBond E z)) i b‖ ∈
          Set.Icc δ (δ + η)) :
    ∫⁻ z, w z ∂(Measure.pi μ) ≤
      ENNReal.ofReal (((hX.boxNontreeBonds hL R).ncard : ℝ) *
        haarDensitySup hG a * (finrank ℝ (LieSpace hG) : ℝ) * (η / δ) *
        volume.real (opClosedBall hG a)) := by
  classical
  let S : Finset E := {e | e.1 ∈ hX.boxNontreeBonds hL R}
  have hS (e : E) : e ∈ S ↔ e.1 ∈ hX.boxNontreeBonds hL R := by simp [S]
  have hSc : (S : Set E)ᶜ = {e : E | e.1 ∉ hX.boxNontreeBonds hL R} := by ext e; simp [hS]
  have hcard : S.card = (hX.boxNontreeBonds hL R).ncard := by
    rw [← Finset.card_map (Embedding.subtype (· ∈ E)), ← Set.ncard_coe_finset]
    congr 1
    ext e
    simpa [hS] using fun he ↦ hE he
  rw [← hcard]
  refine lintegral_pi_boxFluctuation_shell_le (ℓ := ℓ) (P := P) (X := X) hG R S Subtype.val
    (fun z ↦ Data.ofBond (updateFinset V.toBond E z)) w r δ η a μ
    (fun e he ↦ hμ e ((hS e).1 he)) V₀ hr hδ hη hle ha hw
    (fun e he ↦ (hX.boxNontreeBonds_subset hL R ((hS e).1 he)).1)
    (fun z e _ ↦ dite_eq_left e.2) (hSc ▸ hV₀) (fun z z' h e he ↦ ?_) fun z hz ↦ ?_
  · rw [Data.toBond_ofBond, Data.toBond_ofBond]
    by_cases heE : e ∈ E
    · have hzz : z ⟨e, heE⟩ = z' ⟨e, heE⟩ :=
        h (hSc ▸ fun heT ↦ ((hX.mem_boxNontreeBonds hL R).1 heT).2 he)
      simp only [updateFinset, dite_eq_left heE, hzz]
    · simp only [updateFinset, dite_eq_right heE]
  · obtain ⟨hle_one, i, hi, c, hc, hct, hdev, hlog⟩ := hshell z hz
    have hcT : (⟨i, c⟩ : C.Bond) ∈ hX.boxNontreeBonds hL R :=
      (hX.mem_boxNontreeBonds hL R).2 ⟨⟨hi, hc⟩, fun ⟨_, h⟩ ↦ hct h⟩
    exact ⟨hle_one, ⟨⟨i, c⟩, hE hcT⟩, (hS _).2 hcT, hdev, hlog⟩

end Operation

section Reference

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ}

/-- **The reference data of the box read `V_n` on the bonds in `X` with no end in `Λ_X` only**
(Core, `def:box-fluctuation`(i), `def:box-background`(iii)), where `U^r_0` is defined. -/
theorem boxReferenceData_congr_of_outerBonds (hX : ℓ.IsSmallOld P.toOperationParams X)
    {V V' : GField G (C.cellNum n)} (hV : ℓ.IsBoxDefinedAt P X 𝔫 R s V)
    (h : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V b.1 b.2) :
    ℓ.boxReferenceData P X 𝔫 R s V' = ℓ.boxReferenceData P X 𝔫 R s V := by
  rw [boxReferenceData, boxReferenceData, boxReferenceField, boxReferenceField,
    hX.boxMinimiserAt_congr_of_outerBonds hV h]

/-- **The reference data of the box are fixed by the exterior field** (Core,
`def:box-fluctuation`(i); Supplement, the proof of `eq:excess-tests`, "condition on the external
field"): if no bond of `E` is a bond of the scale `n` in `X` without an end in `Λ_X`, then the
reference data at the field which is `z` on `E` and `V` elsewhere are those at `V`, where `U^r_0`
is defined at `V`. -/
theorem boxReferenceData_ofBond_updateFinset (hX : ℓ.IsSmallOld P.toOperationParams X)
    {E : Finset C.Bond} {V : Data G C.toScales} (hV : ℓ.IsBoxDefinedAt P X 𝔫 R s (V n))
    (hE : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), (⟨n, b⟩ : C.Bond) ∉ E) (z : E → G.carrier) :
    ℓ.boxReferenceData P X 𝔫 R s (Data.ofBond (updateFinset V.toBond E z) n) =
      ℓ.boxReferenceData P X 𝔫 R s (V n) :=
  hX.boxReferenceData_congr_of_outerBonds hV fun b hb ↦ dite_eq_right (hE b hb)

end Reference

end IsSmallOld

section TestChange

variable {CA CB : CubeSystem} {nA nB : ℕ} {ℓA : Label CA nA} {ℓB : Label CB nB}
  {PA PB : ROperationParams} {XA : Finset (CA.pi nA ℓA.ord_le).Idx}
  {XB : Finset (CB.pi nB ℓB.ord_le).Idx}

/-- **The volume estimate for a displaced box test** (Supplement, the proof of
`eq:excess-tests`; Core, `def:box-fluctuation`(iv)). The data of run A are `z` on the bonds of
`E`, which contains the nontree bonds of `𝐁₀` with Haar measure, and `V` elsewhere; the data and
the reference of run B are any functions of `z`. If the measurable weight `w ≤ 1` lives where the
sharp box test passes in B and fails in A, its integral is at most the one-bond bound for the
shell `[δ'_n, δ'_n + 12 d]` per nontree bond of `𝐁₀`. The comparison `hmatch` of the links after
gauging, by `d` at a partner in B of each nontree bond, is assumed here on the support of `w`
(expected from the displacement estimate preceding `eq:excess-tests`), and so is the order of
the two thresholds (equal at the shared scales of shifted runs, [WL] `lem:shared-parameters`(i)). -/
theorem IsSmallOld.lintegral_pi_le_of_boxFluctuationTest_change
    (hXA : ℓA.IsSmallOld PA.toOperationParams XA) (hXB : ℓB.IsSmallOld PB.toOperationParams XB)
    (hLA : 28 ≤ CA.L) (hLB : 28 ≤ CB.L) (R S : SignedPerm (Fin 4)) (E : Finset CA.Bond)
    (hE : hXA.boxNontreeBonds hLA R ⊆ E)
    (μ : E → Measure G.carrier) [∀ e, IsProbabilityMeasure (μ e)]
    (hμ : ∀ e : E, e.1 ∈ hXA.boxNontreeBonds hLA R → μ e = haar G)
    (V : Data G CA.toScales) (V₀ : (E → G.carrier) → Data G CA.toScales)
    (hV₀ : DependsOn V₀ {e : E | e.1 ∉ hXA.boxNontreeBonds hLA R})
    (W₀ W : (E → G.carrier) → Data G CB.toScales) (w : (E → G.carrier) → ℝ≥0∞) (d r a : ℝ)
    (hr : G.IsLogRadius r) (hr2 : r ≤ 1 / 2) (hδ : PB.δ' nB ≤ PA.δ' nA) (hd : 0 ≤ d)
    (hsmall : PA.δ' nA + d ≤ r) (hle : PA.δ' nA + 12 * d ≤ a) (ha : a < Real.log 2)
    (hw : Measurable w)
    (htest : ∀ z, w z ≠ 0 → w z ≤ 1 ∧ hXB.boxFluctuationTest hLB S (W₀ z) (W z) = 1 ∧
      hXA.boxFluctuationTest hLA R (V₀ z) (Data.ofBond (updateFinset V.toBond E z)) = 0)
    (hmatch : ∀ z, w z ≠ 0 → ∀ i (hi : i ≤ CA.k), ∀ b ∈ hXA.boxBonds hLA i hi,
      b ∉ ℓA.boxTree PA.toOperationParams XA R i hi →
      ∃ j, ∃ hj : j ≤ CB.k, ∃ c ∈ hXB.boxBonds hLB j hj,
        linkDist (ℓA.boxGaugedData PA.toOperationParams XA R (V₀ z)
            (Data.ofBond (updateFinset V.toBond E z)) i)
          (ℓB.boxGaugedData PB.toOperationParams XB S (W₀ z) (W z) j) b c +
        linkDist (V₀ z i) (W₀ z j) b c ≤ d) :
    ∫⁻ z, w z ∂(Measure.pi μ) ≤
      ENNReal.ofReal (((hXA.boxNontreeBonds hLA R).ncard : ℝ) *
        haarDensitySup hG a * (finrank ℝ (LieSpace hG) : ℝ) * (12 * d / PA.δ' nA) *
        volume.real (opClosedBall hG a)) :=
  hXA.lintegral_pi_boxFluctuation_shell_le_ncard hG hLA R E hE μ hμ V V₀ hV₀ w r (PA.δ' nA)
    (12 * d) a hr (PA.δ'_pos nA) (by positivity) hle ha hw fun z hz ↦
      ⟨(htest z hz).1, hXA.exists_boxFluctuation_mem_shell_of_threshold_add_le hXB hLA hLB R S
        (V₀ z) _ (W₀ z) (W z) d r hδ hd hsmall hr2 (htest z hz).2.1 (htest z hz).2.2
        (hmatch z hz)⟩

end TestChange

end CoreLean.WilsonLoop.Label
