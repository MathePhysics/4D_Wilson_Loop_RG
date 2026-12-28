module

public import CoreLean.WilsonLoop.Core.TransportedData
public import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# The covariance and the locality of the localised minimiser of the averages

Core, `lem:component-weight`(iv), proof, "The invariance": the configuration `U_ι(U)` which is formed from the averages of a gauge field `U` reads `U` on the
bonds of the support `Y` only, and it is transformed by a gauge transformation which is constant on the blocks. The data with the transport factor
(`transportedData`) are transformed at both ends by the value at the centre of the block of the end, also at the bonds which leave `Ω_{n+1}`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks DomainSeq

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- The transport factor of the averages of `F^w` at `z`. -/
theorem DomainSeq.outerTransport_gauge {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (𝔱 : TransportRule G S) (Vn : GField G (S.cellNum n))
    (w : Site S.size → G.carrier) (z : Site S.size) :
    outerTransport 𝔱 (D.Ω (n + 1)) n hn (Vn.gauge fun y => w ((S.cells n (Nat.le_of_succ_le hn)).centre y)) z =
      w ((S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf z)) * outerTransport 𝔱 (D.Ω (n + 1)) n hn Vn z * (w (D.stepCentre n hn z))⁻¹ := by
  by_cases hz : z ∈ D.Ω (n + 1)
  · rw [outerTransport, outerTransport, ite_eq_left hz, ite_eq_left hz, stepCentre_of_mem hz, mul_one, mul_inv_cancel]
  · rw [outerTransport, outerTransport, ite_eq_right hz, ite_eq_right hz, stepCentre_of_notMem hz]
    refine (𝔱.transport_gauge n hn Vn _ _).trans ?_
    exact congrArg (fun q => w q * 𝔱.transport n hn Vn ((S.cells n (Nat.le_of_succ_le hn)).cubeOf z) *
      (w ((S.cells n (Nat.le_of_succ_le hn)).centre ((S.cells n (Nat.le_of_succ_le hn)).cubeOf z)))⁻¹) (Scales.centre_blockCentre_cubeOf hn z)

/-- **The data with the transport factor are covariant** at every bond, also at those which leave `Ω_{n+1}`. -/
theorem DomainSeq.transportedData_gauge {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R)
    (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) (w : Site S.size → G.carrier) {i : ℕ} (hi : i ≤ S.k) (μ : Fin 4) (y : Site (S.cellNum i)) :
    transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn (V'.gauge fun y => w ((S.cells (n + 1) hn).centre y))
        (Vn.gauge fun y => w ((S.cells n (Nat.le_of_succ_le hn)).centre y)) i μ y =
      (transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn V' Vn).gauge (fun z => w (D.stepCentre n hn z)) i μ y := by
  by_cases hm : (μ, y) ∈ S.bondsMeeting i hi (D.Ω (n + 1))
  · rw [Data.gauge_apply_of_le _ _ hi, GField.gauge, transportedData_of_mem hi hm, transportedData_of_mem hi hm, D.outerTransport_gauge, D.outerTransport_gauge]
    have h1 := boundaryData_gauge_apply_of_mem_bondsMeeting (D := D) (P := P) (hn := hn) V' Vn w hi hm
    rw [boundaryData] at h1
    rw [h1]
    have key : ∀ a b o o' m s s' : G.carrier, (a * o * s⁻¹)⁻¹ * (a * m * b⁻¹) * (b * o' * s'⁻¹) = s * (o⁻¹ * m * o') * s'⁻¹ := fun a b o o' m s s' => by group
    exact key _ _ _ _ _ _ _
  · rw [Data.gauge_apply_of_le _ _ hi, GField.gauge, transportedData_of_notMem hi hm, transportedData_of_notMem hi hm]
    have h2 : ¬ (S.cells i hi).centre y ∈ D.Ω (n + 1) ∧ ¬ (S.cells i hi).centre (y + unit _ μ) ∈ D.Ω (n + 1) :=
      not_or.1 fun h => hm (Scales.mem_bondsMeeting.2 h)
    have h1 := boundaryData_gauge_apply (D := D) (P := P) (hn := hn) V' Vn w hi (iff_of_false h2.1 h2.2)
    rw [Data.gauge_apply_of_le _ _ hi, GField.gauge] at h1
    exact h1

/-- **The data with the transport factor read the field on `Y` only**, at the bonds in a union `Y` of cells of `T^{(n+1)}`. -/
theorem transportedData_eqOnBondsUpTo {hr : G.IsLogRadius r} (𝔱 : TransportRule G S) (Ω : Finset (Site S.size)) {Y : Finset (Site S.size)}
    (hY : (S.cells (n + 1) hn).IsUnion Y) {F F' : GField G S.size} (h : EqOnBondsIn Y F F') :
    (transportedData S hr 𝔱 Ω n hn (fieldAverage S hr (n + 1) hn F) (fieldAverage S hr n (Nat.le_of_succ_le hn) F)).EqOnBondsUpTo (n + 1) Y
      (transportedData S hr 𝔱 Ω n hn (fieldAverage S hr (n + 1) hn F') (fieldAverage S hr n (Nat.le_of_succ_le hn) F')) := by
  have hnk := Nat.le_of_succ_le hn
  have hYn : (S.cells n hnk).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ n.le_succ)
  have hav : ∀ {i : ℕ} (hi : i ≤ S.k), i ≤ n + 1 → ∀ μ y, (S.cells i hi).centre y ∈ Y → (S.cells i hi).centre (y + unit _ μ) ∈ Y →
      fieldAverage S hr i hi F μ y = fieldAverage S hr i hi F' μ y := fun hi hin μ y h1 h2 =>
    fieldAverage_apply_congr S hr hn hY (fun μ x hx hx' => h (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)) hin μ y h1 h2
  have ha : ∀ {i : ℕ} (hi : i ≤ S.k), i ≤ n + 1 → EqOnBondsIn (n := S.cellNum i) ((S.cells i hi).pointsIn Y) (fieldAverage S hr i hi F) (fieldAverage S hr i hi F') :=
    fun hi hin b hb => hav hi hin b.1 b.2 (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1) (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).2)
  have hout : ∀ z ∈ Y, outerTransport 𝔱 Ω n hn (fieldAverage S hr n hnk F) z = outerTransport 𝔱 Ω n hn (fieldAverage S hr n hnk F') z := fun z hz => by
    unfold outerTransport
    split_ifs
    · rfl
    · refine 𝔱.transport_congr n hn _ _ _ (EqOnBondsIn.eqOnBlock hn (ha hnk n.le_succ) fun v hv => CubeGrid.mem_pointsIn.2 ?_)
      have h1 := (CubeGrid.mem_children.1 hv).trans (CubeGrid.parent_cubeOf (Scales.grid_side_dvd _ _ n.le_succ) z)
      exact hY z hz (CubeGrid.mem_sites.2 ((CubeGrid.cubeOf_centre_eq_parent (Scales.grid_side_dvd _ _ n.le_succ) v).trans h1))
  refine Data.eqOnBondsUpTo_iff.2 fun i hi hin b hb => ?_
  have hb1 := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1
  have hb2 := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).2
  obtain ⟨μ, y⟩ := b
  by_cases hm : (μ, y) ∈ S.bondsMeeting i hi Ω
  · have h1 := EqOnBondsIn.straightExt (hn := hn) (ha hn le_rfl) hY
    refine (transportedData_of_mem hi hm).trans (Eq.trans ?_ (transportedData_of_mem hi hm).symm)
    refine congrArg₂ (· * ·) (congrArg₂ (fun p q : G.carrier => p⁻¹ * q) (hout _ hb1) ?_) (hout _ hb2)
    refine (mixedData_of_mem hi hm).trans (Eq.trans ?_ (mixedData_of_mem hi hm).symm)
    exact fieldAverage_apply_congr S hr hn hY (fun μ x hx hx' => h1 (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)) hin μ y hb1 hb2
  · have h1 := EqOnBondsIn.straightExt (hn := hnk) (ha hnk n.le_succ) hYn
    refine (transportedData_of_notMem hi hm).trans (Eq.trans ?_ (transportedData_of_notMem hi hm).symm)
    refine (mixedData_of_notMem hi hm).trans (Eq.trans ?_ (mixedData_of_notMem hi hm).symm)
    exact fieldAverage_apply_congr S hr hn hY (fun μ x hx hx' => h1 (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)) hin μ y hb1 hb2

namespace DomainSeq

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {P : BoundaryNumbers G S e R} {Y : Finset (Site S.size)}

/-- **The localised minimiser of the averages is local and covariant** (Core, `lem:component-weight`(iv), proof, "The invariance"): if `F'` is on the bonds of `Y`
the transform of `F` by `w`, and the data of the averages of `F` are regular, the minimiser for `F'` is the transform of that for `F` by the values of `w`
at the centres of the blocks. -/
theorem transportedMinimiser_gauge_of_eqOnBondsIn [NeZero N] (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc) (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y)
    (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ} (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L) (hY : (S.cells (n + 1) hn).IsUnion Y) (hΩ1 : (D.boundarySeq P Y n hn).Ω 1 ⊆ Y)
    (hΩ2 : (D.boundarySeq P Y n hn).Ω (n + 2) = ∅) {F F' : GField G S.size} (w : Site S.size → G.carrier) (h : EqOnBondsIn Y F' (F.gauge w))
    (hV : IsRegularData P.hr (D.boundarySeq P Y n hn) Y (transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn (fieldAverage S P.hr (n + 1) hn F)
      (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)) P.a₁v) :
    D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F') (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F') =
      (D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).gauge
        fun z => w (D.stepCentre n hn z) := by
  rw [transportedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc, transportedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc,
    ← axialMinimiser_gauge hRM hWL hW hM ha₁ hV _ fun F hF => D.isAxialGauge_gauge_stepCentre (boundarySeq_Ω_subset (n + 1)) hΩ2 hF w]
  refine Data.EqOnBondsUpTo.axialMinimiser_eq (n := n + 1) ?_ hn hY hΩ1 hΩ2
  refine Set.EqOn.trans (transportedData_eqOnBondsUpTo (hr := P.hr) P.𝔱 (D.Ω (n + 1)) hY h) (Data.eqOnBondsUpTo_iff.2 fun i hi _ b _ => ?_)
  rw [fieldAverage_gauge, fieldAverage_gauge]
  exact D.transportedData_gauge P _ _ w hi b.1 b.2

end DomainSeq

end WilsonLoop

end CoreLean

end
