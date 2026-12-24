module

public import CoreLean.RetainedLandauBoxGeometry
public import CoreLean.RetainedLandauGaugeRegularity
public import CoreLean.SupportContinuation

@[expose] public section

/-! The gauge of the enlarged box and its extension by the identity. -/

namespace CoreLean.RetainedGauge

open Lattices SequenceAverages LatticePaths LatticeKappa RelativeAverage RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The original box field extended by the identity to the chosen fine lattice. -/
def coverFieldOnTorus (n : ℕ) (P : Set CoverSite) (U : Fin 4 → CoverSite → GLN) : Config N n := by
  classical
  exact fun μ y =>
    if h : ∃ x ∈ P, x + coverUnit μ ∈ P ∧ reduceCover n x = y then U μ (Classical.choose h) else 1

theorem coverFieldOnTorus_inside (P : Set CoverSite) (U : Fin 4 → CoverSite → GLN)
    (hP : Set.InjOn (reduceCover n) P) (μ : Fin 4) {x : CoverSite}
    (hx : x ∈ P) (hx' : x + coverUnit μ ∈ P) :
    coverFieldOnTorus n P U μ (reduceCover n x) = U μ x := by
  have h : ∃ z ∈ P, z + coverUnit μ ∈ P ∧ reduceCover n z = reduceCover n x := ⟨x, hx, hx', rfl⟩
  simp only [coverFieldOnTorus, dite_eq_left h]
  exact congrArg (U μ) (hP (Classical.choose_spec h).1 hx (Classical.choose_spec h).2.2)

theorem coverFieldOnTorus_mem (P : Set CoverSite) (U : Fin 4 → CoverSite → GLN) (G : GaugeGroup N)
    (hU : ∀ μ x, x ∈ P → x + coverUnit μ ∈ P → U μ x ∈ G.carrier) :
    IsGField G (coverFieldOnTorus n P U) := by
  intro μ y
  unfold coverFieldOnTorus
  split
  · rename_i h
    exact hU μ _ (Classical.choose_spec h).1 (Classical.choose_spec h).2.1
  · exact G.carrier.one_mem

theorem coverStencil_zero {E : Type*} (F : Fin 4 → CoverSite → E) (x : CoverSite) (μ : Fin 4) :
    coverStencil F x μ 0 = F μ x := by
  unfold coverStencil
  rw [show (fun ν : Fin 4 => if ((0 : Site 8) ν).val < 4 then (((0 : Site 8) ν).val : ℤ)
    else (((0 : Site 8) ν).val : ℤ) - 8) = (0 : CoverSite) by funext ν; simp, add_zero]

theorem coverStencil_unit {E : Type*} (F : Fin 4 → CoverSite → E) (x : CoverSite)
    (μ ν : Fin 4) : coverStencil F x μ (unit 8 ν) = F μ (x + coverUnit ν) := by
  unfold coverStencil
  congr 1
  funext i
  by_cases h : i = ν
  · subst i
    have hVal : (if ((1 : ZMod 8).val < 4) then (((1 : ZMod 8).val : ℤ)) else
        (((1 : ZMod 8).val : ℤ)) - 8) = 1 := by decide
    simpa only [coverUnit, unit, Pi.add_apply, Pi.single_eq_same] using
      congrArg (fun t : ℤ => x ν + t) hVal
  · simp [coverUnit, unit, h]

/-- A covering plaquette is unchanged by reduction within an embedded box. -/
theorem coverFieldOnTorus_plaquette (P : Set CoverSite) (U : Fin 4 → CoverSite → GLN)
    (hP : Set.InjOn (reduceCover n) P) (μ ν : Fin 4) {x : CoverSite} (hx : CoverPlaqIn P μ ν x) :
    plaq (coverFieldOnTorus n P U) μ ν (reduceCover n x) = coverPlaquette U μ ν x := by
  obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := hx
  have hxνμ : x + coverUnit ν + coverUnit μ ∈ P := by
    rw [show x + coverUnit ν + coverUnit μ = x + coverUnit μ + coverUnit ν by abel]
    exact hxμν
  rw [coverPlaquette, plaq_eq, plaq_eq, zero_add, zero_add,
    coverStencil_zero, coverStencil_zero, coverStencil_unit, coverStencil_unit,
    ← reduceCover_step, ← reduceCover_step,
    coverFieldOnTorus_inside P U hP μ hx₀ hxμ, coverFieldOnTorus_inside P U hP ν hxμ hxμν,
    coverFieldOnTorus_inside P U hP μ hxν hxνμ, coverFieldOnTorus_inside P U hP ν hx₀ hxν]

/-- A tree transport of a G-valued field is G-valued. -/
theorem treeGauge_mem_of_group (G : GaugeGroup N) (U : Config N n) (hU : IsGField G U)
    (first x : Site n) : treeGauge U first x ∈ G.carrier := by
  have hLine (d : Fin 4) (b : Fin 4 → ℕ) (k : ℕ) : lineProd U first b d k ∈ G.carrier := by
    induction k with
    | zero => rw [lineProd_zero]; exact G.carrier.one_mem
    | succ k ih => rw [lineProd_succ]; exact G.carrier.mul_mem ih (hU _ _)
  unfold treeGauge treeHol
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (hLine _ _ _) (hLine _ _ _))
    (hLine _ _ _)) (hLine _ _ _)

/-- The tree-gauged field on the enlarged box, with identity on every other bond. -/
def gaugedCoverExtension (P : Set CoverSite) (U : Fin 4 → CoverSite → GLN)
    (w : Site n → GLN) : Config N n := by
  classical
  exact fun μ y =>
    if ∃ x ∈ P, x + coverUnit μ ∈ P ∧ reduceCover n x = y then
      (coverFieldOnTorus n P U).gauge w μ y else 1

theorem gaugedCoverExtension_inside (P : Set CoverSite) (U : Fin 4 → CoverSite → GLN)
    (w : Site n → GLN) (hP : Set.InjOn (reduceCover n) P) (μ : Fin 4) {x : CoverSite}
    (hx : x ∈ P) (hx' : x + coverUnit μ ∈ P) :
    gaugedCoverExtension P U w μ (reduceCover n x) =
      w (reduceCover n x) * U μ x * (w (reduceCover n (x + coverUnit μ)))⁻¹ := by
  have h : ∃ z ∈ P, z + coverUnit μ ∈ P ∧ reduceCover n z = reduceCover n x := ⟨x, hx, hx', rfl⟩
  simp only [gaugedCoverExtension, ite_eq_left h, Config.gauge, reduceCover_step,
    coverFieldOnTorus_inside P U hP μ hx hx']

theorem gaugedCoverExtension_mem (P : Set CoverSite) (U : Fin 4 → CoverSite → GLN) (G : GaugeGroup N)
    (hU : ∀ μ x, x ∈ P → x + coverUnit μ ∈ P → U μ x ∈ G.carrier)
    (w : Site n → GLN) (hw : ∀ x, w x ∈ G.carrier) :
    IsGField G (gaugedCoverExtension P U w) := by
  intro μ y
  unfold gaugedCoverExtension
  split
  · exact G.carrier.mul_mem (G.carrier.mul_mem (hw _) (coverFieldOnTorus_mem P U G hU μ y))
      (G.carrier.inv_mem (hw _))
  · exact G.carrier.one_mem

/-- The covering point indexed by the same offset as the cube gauge. -/
def CoverGridBox.offsetPoint (B : CoverGridBox) (width margin : ℕ) (d : Fin 4 → ℕ) : CoverSite :=
  B.firstFine width margin + fun μ => (d μ : ℤ)

theorem CoverGridBox.offsetPoint_mem (B : CoverGridBox) {width : ℕ} (hOdd : Odd width)
    (margin : ℕ) (d : Fin 4 → ℕ) :
    B.offsetPoint width margin d ∈ B.fineSites width margin ↔ InBox (B.fineLengths width margin) d := by
  rw [B.fineSites_iff hOdd]
  refine ⟨?_, fun hd => ⟨d, hd, rfl⟩⟩
  rintro ⟨d', hd', h⟩
  have he : d = d' := by
    funext μ
    have H := congrFun h μ
    change B.firstFine width margin μ + (d μ : ℤ) = B.firstFine width margin μ + (d' μ : ℤ) at H
    omega
  rwa [he]

theorem CoverGridBox.offsetPoint_step (B : CoverGridBox) (width margin : ℕ) (d : Fin 4 → ℕ) (μ : Fin 4) :
    B.offsetPoint width margin d + coverUnit μ =
      B.offsetPoint width margin (Function.update d μ (d μ + 1)) := by
  funext ν
  by_cases h : ν = μ
  · subst ν
    simp [offsetPoint, coverUnit, add_assoc]
  · simp [offsetPoint, coverUnit, h]

theorem CoverGridBox.reduceCover_offset (B : CoverGridBox) (width margin n : ℕ) (d : Fin 4 → ℕ) :
    reduceCover n (B.offsetPoint width margin d) = pt (reduceCover n (B.firstFine width margin)) d := by
  rw [offsetPoint, reduceCover_add]
  funext μ
  simp [reduceCover, pt]
-- Reduction at each corner unfolds both the covering and torus coordinates.
/-- The checked cube gauge gives one global fine-field bound after extending by 1. -/
theorem exists_gaugedCoverExtension_bounds (B : CoverGridBox) {width : ℕ} (hOdd : Odd width)
    (margin ℓ : ℕ) (hLen : ∀ μ, B.fineLengths width margin μ ≤ ℓ)
    (hPeriod : ∀ μ, B.fineLengths width margin μ < n)
    (G : GaugeGroup N) (U : Fin 4 → CoverSite → GLN) (ε : ℝ) (hε : 0 ≤ ε) :
    let P := B.fineSites width margin
    (∀ μ x, x ∈ P → x + coverUnit μ ∈ P → U μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → CoverPlaqIn P μ ν x → hs ((coverPlaquette U μ ν x : Mat) - 1) ≤ ε) →
    ∃ w : Site n → GLN, (∀ x, w x ∈ G.carrier) ∧
      IsGField G (gaugedCoverExtension P U w) ∧
      ∀ μ x, hs ((gaugedCoverExtension P U w μ x : Mat) - 1) ≤ 3 * ℓ * ε ∧
        ‖(gaugedCoverExtension P U w μ x : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε := by
  intro P hU hPlaq
  let T := coverFieldOnTorus n P U
  let first := reduceCover n (B.firstFine width margin)
  let lengths := B.fineLengths width margin
  let t := fun d => B.offsetPoint width margin d
  have hinj : Set.InjOn (reduceCover n) P := B.reduceCover_injOn width margin n hPeriod
  have hT : IsGField G T := coverFieldOnTorus_mem P U G hU
  have hPt (d : Fin 4 → ℕ) : reduceCover n (t d) = pt first d := B.reduceCover_offset width margin n d
  have ht (d : Fin 4 → ℕ) : t d ∈ P ↔ InBox lengths d := B.offsetPoint_mem hOdd margin d
  have hPlus (d : Fin 4 → ℕ) (μ : Fin 4) (hd : InBox lengths d) (hμ : d μ + 1 < lengths μ) :
      t d + coverUnit μ ∈ P := by
    rw [show t d + coverUnit μ = t (Function.update d μ (d μ + 1)) from B.offsetPoint_step width margin d μ]
    exact (ht _).2 (inBox_succ hd hμ)
  have hB : BoxData T first lengths ε := by
    refine ⟨fun d μ _ _ => G.unitary _ (hT μ (pt first d)), ?_⟩
    intro d μ ν hμν hd hdμ hdν
    have hp : CoverPlaqIn P μ ν (t d) := by
      refine ⟨(ht _).2 hd, hPlus d μ hd hdμ, hPlus d ν hd hdν, ?_⟩
      rw [show t d + coverUnit μ = t (Function.update d μ (d μ + 1)) from B.offsetPoint_step width margin d μ]
      exact hPlus _ ν (inBox_succ hd hdμ) (by rwa [Function.update_of_ne hμν.ne.symm])
    rw [← hPt, show plaq T μ ν (reduceCover n (t d)) = coverPlaquette U μ ν (t d) from
      coverFieldOnTorus_plaquette P U hinj μ ν hp]
    exact hPlaq μ ν _ hμν.ne hp
  let w := treeGauge T first
  have hw := treeGauge_mem_of_group G T hT first
  refine ⟨w, hw, gaugedCoverExtension_mem P U G hU w hw, ?_⟩
  intro μ y
  by_cases he : ∃ x ∈ P, x + coverUnit μ ∈ P ∧ reduceCover n x = y
  · obtain ⟨x, hx, hx', rfl⟩ := he
    obtain ⟨d, hd, rfl⟩ := (B.fineSites_iff hOdd margin x).1 hx
    have hμ : d μ + 1 < lengths μ := by
      change B.offsetPoint width margin d + coverUnit μ ∈ P at hx'
      rw [B.offsetPoint_step] at hx'
      have H := (ht (Function.update d μ (d μ + 1))).1 hx' μ
      simpa only [Function.update_self] using H
    change (t d) ∈ P at hx
    have he : ∃ x ∈ P, x + coverUnit μ ∈ P ∧ reduceCover n x = reduceCover n (t d) :=
      ⟨t d, hx, hx', rfl⟩
    have hExt : gaugedCoverExtension P U w μ (reduceCover n (t d)) = T.gauge w μ (reduceCover n (t d)) := by
      rw [gaugedCoverExtension, ite_eq_left he]
    change hs ((gaugedCoverExtension P U w μ (reduceCover n (t d)) : Mat) - 1) ≤ 3 * ℓ * ε ∧
      ‖(gaugedCoverExtension P U w μ (reduceCover n (t d)) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε
    rw [hExt, hPt]
    exact cube_gauge hLen (fun ν => (hPeriod ν).le) hε hB hd hμ
  · simp only [gaugedCoverExtension, ite_eq_right he, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩

end

end CoreLean.RetainedGauge
