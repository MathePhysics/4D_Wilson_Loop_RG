module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSame
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamily

@[expose] public section

/-!
# The local minimiser of a step in a component

The local minimiser `U_𝖸` of a step (Core, `def:boundary-field`(i)) is formed with the fields on all of `𝖸`, a union of sets which belong to the
components of the region of the large fields.  In one component it is the minimiser formed with the fields of this component and with the trivial
field elsewhere (Core, the proof of `thm:step-density`: "are functions of the fields in one component of `Z_{n+1}`").

* `Scales.fill`: a field of `T^{(j)}` inside a set, and `1` elsewhere.
* `isRegularData_mixedData_fill`: the regularity of the data so formed.
* `Label.step_localisedField_congr_layers`: the local field reads the fields on the bonds of the layers only.
* `Label.fillField`, `Label.fillField_eq`: the local field in a component.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **A field of `T^{(j)}` inside `A`**: the field at the bonds with both ends in `A`, and `1` at the others. -/
def Scales.fill (S : Scales) (j : ℕ) (hj : j ≤ S.k) (A : Finset (Site S.size)) (V : GField G (S.cellNum j)) : GField G (S.cellNum j) := fun μ y =>
  if (S.cells j hj).centre y ∈ A ∧ (S.cells j hj).centre (y + unit _ μ) ∈ A then V μ y else 1

section Fill

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k} {A B : Finset (Site S.size)} {V : GField G (S.cellNum j)}

/-- The field inside `A` reads the bonds in `A` only. -/
theorem Scales.fill_congr {V' : GField G (S.cellNum j)}
    (h : ∀ b : Fin 4 × Site (S.cellNum j), (S.cells j hj).centre b.2 ∈ A → (S.cells j hj).centre (b.2 + unit _ b.1) ∈ A → V b.1 b.2 = V' b.1 b.2) :
    S.fill j hj A V = S.fill j hj A V' := by
  funext μ y
  unfold Scales.fill
  split_ifs with h1
  exacts [h (μ, y) h1.1 h1.2, rfl]

theorem Scales.measurable_fill : Measurable (S.fill j hj A : GField G (S.cellNum j) → GField G (S.cellNum j)) := by
  refine Measurable.of_eval fun μ => Measurable.of_eval fun y => ?_
  unfold Scales.fill
  split_ifs
  exacts [(measurable_pi_apply y).comp (measurable_pi_apply μ), measurable_const]

theorem straightExt_one : straightExt S j hj (1 : GField G (S.cellNum j)) = 1 := by
  funext μ x
  unfold straightExt
  split_ifs <;> rfl

end Fill

section Data

variable {S : Scales} {r : ℝ} {hr : G.IsLogRadius r} {Ω Z A W : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k} {V₁ V₁' : GField G (S.cellNum (n + 1))}
  {V₀ V₀' : GField G (S.cellNum n)}

/-- **The mixed data in a union of cells of `T^{(n+1)}`** read there `V_{n+1}` on the bonds with an end in `Ω` and `V_n` on the bonds with no end in `Ω`. -/
theorem mixedData_congr_on [CompactSpace G.carrier] (hZ : (S.cells (n + 1) hn).IsUnion Z) (hΩ : (S.cells (n + 1) hn).IsUnion Ω)
    (h₁ : ∀ b ∈ S.bondsMeeting (n + 1) hn Ω, (S.cells (n + 1) hn).centre b.2 ∈ Z → (S.cells (n + 1) hn).centre (b.2 + unit _ b.1) ∈ Z →
      V₁ b.1 b.2 = V₁' b.1 b.2)
    (h₀ : ∀ b ∉ S.bondsMeeting n (Nat.le_of_succ_le hn) Ω, (S.cells n (Nat.le_of_succ_le hn)).centre b.2 ∈ Z →
      (S.cells n (Nat.le_of_succ_le hn)).centre (b.2 + unit _ b.1) ∈ Z → V₀ b.1 b.2 = V₀' b.1 b.2) :
    (mixedData S hr Ω n hn V₁ V₀).EqOnBondsUpTo (n + 1) Z (mixedData S hr Ω n hn V₁' V₀') := by
  have hdvd : (S.cells n (Nat.le_of_succ_le hn)).side ∣ (S.cells (n + 1) hn).side := Scales.cells_side_dvd_cells _ hn n.le_succ
  refine Data.eqOnBondsUpTo_iff.2 fun i hi hin => ?_
  rintro ⟨μ, y⟩ hb
  have hy := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1
  have hy' := CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).2
  -- a union of cells contains the centre of the cell with the site
  have hmem : ∀ {j} (hij : i ≤ j) (hj : j ≤ S.k) (w : Site (S.cellNum i)) {X : Finset (Site S.size)}, (S.cells j hj).IsUnion X →
      ((S.cells i hi).centre w ∈ X ↔ (S.cells j hj).centre (CubeGrid.parent (S.cells i hi) (S.cells j hj) w) ∈ X) := fun {j} hij hj w X hX => by
    have h3 : (S.cells j hj).cubeOf ((S.cells i hi).centre w) = CubeGrid.parent (S.cells i hi) (S.cells j hj) w :=
      CubeGrid.mem_sites.1 (CubeGrid.centre_mem_sites_parent (Scales.cells_side_dvd_cells _ hj hij) w)
    exact ⟨fun h => hX _ h (CubeGrid.mem_sites.2 (by rw [CubeGrid.cubeOf_centre, h3])), fun h => hX _ h (CubeGrid.mem_sites.2 (by rw [CubeGrid.cubeOf_centre, h3]))⟩
  by_cases h : (μ, y) ∈ S.bondsMeeting i hi Ω
  · refine (mixedData_of_mem hi h).trans (Eq.trans ?_ (mixedData_of_mem hi h).symm)
    refine Label.fieldAverage_straightExt_congr hin hn μ y fun hp => ?_
    have h4 := (hmem hin hn (y + unit _ μ) hZ).1 hy'
    rw [hp] at h4
    refine h₁ (μ, _) (Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 h).imp (hmem hin hn y hΩ).1 fun h5 => ?_)) ((hmem hin hn y hZ).1 hy) h4
    have h6 := (hmem hin hn (y + unit _ μ) hΩ).1 h5
    rwa [hp] at h6
  · have hout := not_or.1 fun h1 => h (Scales.mem_bondsMeeting.2 h1)
    have hZΩ := hZ.sdiff hΩ
    have h1 : EqOnBondsIn (n := S.cellNum n) ((S.cells n (Nat.le_of_succ_le hn)).pointsIn (Z \ Ω)) V₀ V₀' := fun b hb => by
      have h2 := mem_sdiff.1 (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1)
      have h3 := mem_sdiff.1 (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).2)
      exact h₀ b (fun h4 => (Scales.mem_bondsMeeting.1 h4).elim h2.2 h3.2) h2.1 h3.1
    refine (mixedData_of_notMem hi h).trans (Eq.trans ?_ (mixedData_of_notMem hi h).symm)
    exact fieldAverage_apply_congr S hr hn hZΩ (fun μ x hx hx' => h1.straightExt (hZΩ.of_dvd hdvd) (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)) hin μ y
      (mem_sdiff.2 ⟨hy, hout.1⟩) (mem_sdiff.2 ⟨hy', hout.2⟩)

/-- The mixed data of trivial fields are trivial. -/
theorem mixedData_one [CompactSpace G.carrier] : (mixedData S hr Ω n hn (1 : GField G _) (1 : GField G _)).EqOnBondsUpTo (n + 1) Z (1 : Data G S) := by
  refine Data.eqOnBondsUpTo_iff.2 fun i hi hin b hb => ?_
  by_cases h : b ∈ S.bondsMeeting i hi Ω
  · rw [mixedData_of_mem hi h, straightExt_one, fieldAverage_one]
    rfl
  · rw [mixedData_of_notMem hi h, straightExt_one, fieldAverage_one]
    rfl

/-- **The data with the trivial field outside a union of components are regular** if the data are. -/
theorem isRegularData_mixedData_fill [CompactSpace G.carrier] [NeZero N] {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R} (hD : D.Ω (n + 2) = ∅)
    (hW : (S.cells (n + 1) hn).IsUnion W) (hΩ : (S.cells (n + 1) hn).IsUnion Ω) (hA : (S.cells (n + 1) hn).IsUnion A)
    (hsep : ∀ x ∈ W, ∀ y ∈ W, Blocks.dinf x y ≤ 3 * S.L ^ (n + 1) → (x ∈ A ↔ y ∈ A)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsRegularData hr D W (mixedData S hr Ω n hn V₁ V₀) ε) :
    IsRegularData hr D W (mixedData S hr Ω n hn (S.fill (n + 1) hn A V₁) (S.fill n (Nat.le_of_succ_le hn) (A \ Ω) V₀)) ε := by
  have hout : ∀ {b : Fin 4 × Site (S.cellNum n)}, b ∉ S.bondsMeeting n (Nat.le_of_succ_le hn) Ω → (S.cells n (Nat.le_of_succ_le hn)).centre b.2 ∉ Ω ∧
      (S.cells n (Nat.le_of_succ_le hn)).centre (b.2 + unit _ b.1) ∉ Ω := fun hb => not_or.1 fun h1 => hb (Scales.mem_bondsMeeting.2 h1)
  have h1 : IsRegularData hr D (W ∩ A) (mixedData S hr Ω n hn (S.fill (n + 1) hn A V₁) (S.fill n (Nat.le_of_succ_le hn) (A \ Ω) V₀)) ε :=
    ((mixedData_congr_on (hW.inter hA) hΩ (fun b _ h1 h2 => ite_eq_left ⟨(mem_inter.1 h1).2, (mem_inter.1 h2).2⟩) fun b hb h1 h2 =>
      ite_eq_left ⟨mem_sdiff.2 ⟨(mem_inter.1 h1).2, (hout hb).1⟩, mem_sdiff.2 ⟨(mem_inter.1 h2).2, (hout hb).2⟩⟩).isRegularData_iff hn
      (hW.inter hA) hD).2 (h.mono_set inter_subset_left)
  have h2 : IsRegularData hr D (W \ A) (mixedData S hr Ω n hn (S.fill (n + 1) hn A V₁) (S.fill n (Nat.le_of_succ_le hn) (A \ Ω) V₀)) ε :=
    ((mixedData_congr_on (V₁' := 1) (V₀' := 1) (hW.sdiff hA) hΩ (fun b _ h1 _ => ite_eq_right fun h3 => (mem_sdiff.1 h1).2 h3.1) fun b _ h1 _ =>
      ite_eq_right fun h3 => (mem_sdiff.1 h1).2 (mem_sdiff.1 h3.1).1).isRegularData_iff hn
      (hW.sdiff hA) hD).2 ((mixedData_one.isRegularData_iff hn (hW.sdiff hA) hD).2 fun j hj p hp hpW => (isRegularData_one hr D (W \ A) j hj p hp hpW).trans hε)
  intro j hj p hp hpW
  have hjn : j ≤ n + 1 :=
    let ⟨_, _, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
    DomainSeq.le_of_mem_Ω hD hx
  have hLj : S.L ^ j ≤ S.L ^ (n + 1) := Nat.pow_le_pow_right S.L_pos hjn
  have hs : ∀ (y : Site (S.cellNum j)) μ, Blocks.dinf ((S.cells j hj).centre y) ((S.cells j hj).centre (y + unit _ μ)) ≤ S.L ^ j := fun y μ =>
    ((S.cells j hj).dinf_centre_add_unit_le y μ).trans_eq (S.cells_side j hj)
  have hc : ∀ x ∈ DomainSeq.plaqCornerSites j hj p, Blocks.dinf ((S.cells j hj).centre p.1) x ≤ 3 * S.L ^ (n + 1) := fun x hx => by
    simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [Blocks.dinf_self]
      exact Nat.zero_le _
    · exact (hs _ _).trans (by omega)
    · exact (hs _ _).trans (by omega)
    · have h3 := hs p.1 p.2.1
      have h4 := hs (p.1 + unit _ p.2.1) p.2.2
      have h5 := Blocks.dinf_triangle ((S.cells j hj).centre p.1) ((S.cells j hj).centre (p.1 + unit _ p.2.1))
        ((S.cells j hj).centre (p.1 + unit _ p.2.1 + unit _ p.2.2))
      omega
  have h0 : (S.cells j hj).centre p.1 ∈ W := hpW (by simp [DomainSeq.plaqCornerSites])
  by_cases hA0 : (S.cells j hj).centre p.1 ∈ A
  · exact h1 j hj p hp fun x hx => mem_inter.2 ⟨hpW hx, (hsep _ h0 _ (hpW hx) (hc x hx)).1 hA0⟩
  · exact h2 j hj p hp fun x hx => mem_sdiff.2 ⟨hpW hx, fun h3 => hA0 ((hsep _ h0 _ (hpW hx) (hc x hx)).2 h3)⟩

end Data

namespace Label

variable [CompactSpace G.carrier] {C : CubeSystem} {P : BoundaryParams C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)}

variable (P σ hLR) in
/-- **The local field of a step formed with the fields in `A`** and the trivial field elsewhere. -/
def fillField (A : Finset (Site C.size)) (V₁ : GField G (C.cellNum (n + 1))) (V₀ : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk (C.fill (n + 1) hk A V₁)
    (C.fill n hk.le (A \ (ℓ.step σ hLR).Ω (n + 1)) V₀)

theorem measurable_fillField (A : Finset (Site C.size)) : Measurable fun p : GField G (C.cellNum (n + 1)) × GField G (C.cellNum n) =>
    fillField P σ hLR A p.1 p.2 := by
  have h1 : Measurable (C.toScales.fill (G := G) (n + 1) hk A) := Scales.measurable_fill
  have h2 : Measurable (C.toScales.fill (G := G) n hk.le (A \ (ℓ.step σ hLR).Ω (n + 1))) := Scales.measurable_fill
  have h3 := (DomainSeq.measurable_localisedField (ℓ.step σ hLR).toDomainSeq P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk).comp (h1.prodMap h2)
  unfold fillField
  exact h3

/-- The local field formed with the fields in `A` reads `V_{n+1}` on the bonds in `A`, and `V_n` on the bonds in `A ∖ Ω_{n+1}`. -/
theorem fillField_congr {A : Finset (Site C.size)} {V₁ V₁' : GField G (C.cellNum (n + 1))} {V₀ V₀' : GField G (C.cellNum n)}
    (h₁ : ∀ b : Fin 4 × Site (C.cellNum (n + 1)), (C.cells (n + 1) hk).centre b.2 ∈ A → (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ A →
      V₁ b.1 b.2 = V₁' b.1 b.2)
    (h₀ : ∀ b : Fin 4 × Site (C.cellNum n), (C.cells n hk.le).centre b.2 ∈ A \ (ℓ.step σ hLR).Ω (n + 1) →
      (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ A \ (ℓ.step σ hLR).Ω (n + 1) → V₀ b.1 b.2 = V₀' b.1 b.2) :
    fillField P σ hLR A V₁ V₀ = fillField P σ hLR A V₁' V₀' := by
  unfold fillField
  rw [Scales.fill_congr h₁, Scales.fill_congr h₀]

section Minimal

variable [NeZero N] (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : ((ℓ.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks ((ℓ.step σ hLR).boundaryRegion n))
    (hW : ((ℓ.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds ((ℓ.step σ hLR).boundaryRegion n)) {B₃ : ℝ}
    (hM : MinimalOrbit P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃)
    (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) {V₁ V₁' : GField G (C.cellNum (n + 1))}
    {V₀ V₀' : GField G (C.cellNum n)}
include hRM hWL hW hM ha₁ ha₀ hc

/-- **The local field of a step reads the fields on the bonds of the layers in `𝖸`**: `V_{n+1}` on the bonds with an end in `Ω_{n+1}`, and `V_n` on the
bonds with no end in `Ω_{n+1}`. -/
theorem step_localisedField_congr_layers
    (h₁ : ∀ b ∈ C.toScales.bondsMeeting (n + 1) hk ((ℓ.step σ hLR).Ω (n + 1)), (C.cells (n + 1) hk).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n →
      (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n → V₁ b.1 b.2 = V₁' b.1 b.2)
    (h₀ : ∀ b ∉ C.toScales.bondsMeeting n hk.le ((ℓ.step σ hLR).Ω (n + 1)), (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n →
      (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n → V₀ b.1 b.2 = V₀' b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n)
    (hb' : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n) :
    (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk V₁ V₀ b.1 b.2 =
      (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk V₁' V₀' b.1 b.2 := by
  have hY := isUnion_boundaryRegion_cells (σ := σ) (hLR := hLR) P
  have hΩ1 : ((ℓ.step σ hLR).boundarySeq P n hk).Ω 1 ⊆ (ℓ.step σ hLR).boundaryRegion n := by
    rw [boundarySeq_Ω, minimalΩ_of_le (by omega)]
    exact inter_subset_right.trans (minimalDomain_subset le_rfl)
  have hbcY := C.toScales.bondCells_subset hk.le (hY.of_dvd (Scales.cells_side_dvd_cells hk.le hk n.le_succ)) hb hb'
  have hdata : ((ℓ.step σ hLR).toDomainSeq.boundaryData P.toBoundaryNumbers n hk V₁ V₀).EqOnBondsUpTo (n + 1) ((ℓ.step σ hLR).boundaryRegion n)
      ((ℓ.step σ hLR).toDomainSeq.boundaryData P.toBoundaryNumbers n hk V₁' V₀') :=
    mixedData_congr_on hY ((ℓ.step σ hLR).toDomainSeq.isUnion_cells hk) h₁ h₀
  unfold DomainSeq.localisedField
  rw [DomainSeq.localisedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc, DomainSeq.localisedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc]
  refine fieldAverage_apply_congr_of_bondCells C.toScales P.hr hk.le b fun μ x hx hx' => ?_
  have hm := (mem_bondsIn (b := (μ, x))).2 ⟨hbcY hx, hbcY hx'⟩
  rw [SupportField.extend_of_mem _ _ hm, SupportField.extend_of_mem _ _ hm]
  exact congrFun (hdata.axialMinimiser_eq hk hY hΩ1 (boundarySeq_Ω_of_lt (Nat.lt_succ_self _))) _

/-- **The local field of a step in a union `A` of components is the local field formed with the fields in `A`.** -/
theorem fillField_eq
    (hV : IsRegularData P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n)
      ((ℓ.step σ hLR).toDomainSeq.boundaryData P.toBoundaryNumbers n hk V₁ V₀) P.a₁v)
    {A : Finset (Site C.size)} (hA : (C.cells (n + 1) hk).IsUnion A)
    (hsep : ∀ x y, x ∉ (ℓ.step σ hLR).Λ (n + 1) → y ∉ (ℓ.step σ hLR).Λ (n + 1) → Blocks.dinf x y ≤ 3 * C.L ^ (n + 1) → x ∈ A → y ∈ A)
    {b : Fin 4 × Site (C.cellNum n)} (hb : (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n)
    (hb' : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n) (hbA : (C.cells n hk.le).centre b.2 ∈ A) :
    fillField P σ hLR A V₁ V₀ b.1 b.2 =
      (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk V₁ V₀ b.1 b.2 := by
  have hYΛ : ∀ {x}, x ∈ (ℓ.step σ hLR).boundaryRegion n → x ∉ (ℓ.step σ hLR).Λ (n + 1) := fun hx => (mem_boundaryRegion.1 hx).2
  refine step_localisedField_congr hRM hWL hW hM ha₁ ha₀ hc ?_ hV hsep (fun b _ h1 h2 => ite_eq_left ⟨h1, h2⟩) (fun b hb h1 h2 => ?_) hb hb' hbA
  · exact isRegularData_mixedData_fill (boundarySeq_Ω_of_lt (Nat.lt_succ_self _)) (isUnion_boundaryRegion_cells P)
      ((ℓ.step σ hLR).toDomainSeq.isUnion_cells hk) hA
      (fun x hx y hy h => ⟨hsep _ _ (hYΛ hx) (hYΛ hy) h, hsep _ _ (hYΛ hy) (hYΛ hx) ((Blocks.dinf_comm _ _).trans_le h)⟩) ha₁ hV
  · have h3 := ((ℓ.step σ hLR).toDomainSeq.mem_layerBonds.1 hb).2
    exact ite_eq_left ⟨mem_sdiff.2 ⟨h1, h3.1⟩, mem_sdiff.2 ⟨h2, h3.2⟩⟩

end Minimal

end Label

end WilsonLoop

end CoreLean

end
