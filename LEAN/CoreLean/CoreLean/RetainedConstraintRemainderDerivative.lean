module

public import CoreLean.RetainedConstraintRemainderLocal
public import CoreLean.RelativeAverageKernelsDeriv

@[expose] public section

/-! The first variation of the physical layer recursion. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
  RelativeAverage RegularAverages MultiscaleAverages BoxGeometry
  AxialStraightLattice BlockFormDirichlet BlockFormDirichlet.LayerBump
  SFBounds LatticePaths AverageHolo
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logUnit" => (fun U : GLN => LogM (U : Mat))
local notation "Nₗ[" S "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The first variation is the chain of one-step differentials along
the actual physical perturbation. -/
def constraintLayerVariation (U : Cfg) (A B : Forms) : ∀ l, Form1 N (Nₗ[S] l)
  | 0 => aC S • B
  | l + 1 => fun ρ y =>
    let V := Mpow (hS S) S.mT S.k (fun _ => True) logUnit U l
    let z := up (hS S) S.mT S.k l y
    let δ := constraintLayerVariation U A B l
    (((2 * hS S + 1 : ℕ) : ℂ)) • Qlin V z ρ (hS S) δ +
      fderiv ℂ (fun B' => Crem V B' z ρ (hS S)) (constraintLayerForm U A l) δ

/-- The first variation of a physical row reads the background
configuration of the corresponding logarithm chart. -/
theorem constraintLayerVariation_step (U : Cfg) (c : LBond S)
    (hn : ∀ l, 4 * hS S + 4 ≤ Nₗ[S] l) {e : ℝ}
    (d : LayerAverageLevelData S U c e) (A B : Forms)
    {l : ℕ} (hl : l < c.scale) {ρ : Fin 4} {x : Fin 4 → ℤ}
    (hx : RB (hS S) c.scale c.val.2.2 (l + 1) x ρ) :
    let V := moveC (d.reference l) (d.relative l)
    let y := img (hS S) (layerChartBase S c l) l x
    let δ := constraintLayerVariation U A B l
    constraintLayerVariation U A B (l + 1) ρ
      (img (hS S) (layerChartBase S c (l + 1)) (l + 1) x) =
      (((2 * hS S + 1 : ℕ) : ℂ)) • Qlin V y ρ (hS S) δ +
        fderiv ℂ (fun B' => Crem V B' y ρ (hS S)) (constraintLayerForm U A l) δ := by
  intro V y δ
  let V' := Mpow (hS S) S.mT S.k (fun _ => True) logUnit U l
  have hEq : (fun B' => relLog V' B' y ρ (hS S)) = fun B' => relLog V B' y ρ (hS S) := by
    apply relLog_fun_local (by have := hn l; omega)
    intro ν z hz hz'
    obtain ⟨v, hv, h₁, h₂, rfl⟩ :=
      box_site (hn l) (layerChartBase S c l) hx.1 hx.2.1 hx.2.2 ⟨hz, hz'⟩
    exact d.agrees l hl ν v ⟨hv, h₁, h₂⟩
  have hQ : Qlin V' y ρ (hS S) = Qlin V y ρ (hS S) := by simp only [Qlin, hEq]
  have hC : (fun B' => Crem V' B' y ρ (hS S)) = fun B' => Crem V B' y ρ (hS S) := by
    funext B'
    simp only [Crem, hQ]
    rw [congrFun hEq B']
  have hBase := LevelsBridge.base_up (hS S) S.mT S.k
    (c0Of S (initialFine_inLat S c)) c.scale l hl (hl.trans_le c.property.1)
  have hup := LevelsBridge.up_img (hS S) S.mT S.k (layerChartBase S c) l
    (hl.trans_le c.property.1) hBase x hx.1
  simp only [constraintLayerVariation, hup]
  change _ • Qlin V' y ρ (hS S) δ + fderiv ℂ (fun B' => Crem V' B' y ρ (hS S))
    (constraintLayerForm U A l) δ = _
  rw [hQ, hC]

-- Read the physical first variation using the proved directional chain rule.
/-- On the same small row data, the first variation at the top level
is the physical Fréchet derivative of the dimensionless average. -/
theorem constraintLayerVariation_top (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (c : LBond S),
      (∀ l, 4 * hS S + 4 ≤ Nₗ[S] l) →
      ∀ e : ℝ, 0 ≤ e → e ≤ ε → LayerAverageLevelData S U c e →
      ∀ (A B : Form1 N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      fderiv ℂ (remMap S (fun _ => True) logUnit U c) A B =
        constraintLayerVariation U A B c.scale c.val.2.2 (layerChartBase S c c.scale) := by
  obtain ⟨εA, hεA, hChart⟩ := constraintLayerForm_analytic (N := N) h hh
  obtain ⟨cD, hcD, hDeriv⟩ := forms_hasDerivAt (N := N) h
  let ε := min εA (cD / 4)
  refine ⟨ε, lt_min hεA (by positivity), ?_⟩
  intro S hSame U c hn e he heε d A B t ht htε hA
  subst h
  let j := c.scale
  let μ := c.val.2.2
  let base := layerChartBase S c
  let V := fun l => moveC (d.reference l) (d.relative l)
  let L : ℝ := ((2 * hS S + 1 : ℕ) : ℝ)
  let s₀ := fun l => 2 * t * (L ^ (j - l))⁻¹
  let Bf := fun z : ℂ => constraintLayerForm U (A + z • B)
  have heA : e ≤ εA := heε.trans (min_le_left _ _)
  have htA : t ≤ εA := htε.trans (min_le_left _ _)
  have heD : e ≤ cD / 4 := heε.trans (min_le_right _ _)
  have htD : t ≤ cD / 4 := htε.trans (min_le_right _ _)
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hq (l : ℕ) : (L ^ (j - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hs (l : ℕ) : s₀ l ≤ 2 * t := mul_le_of_le_one_right (by positivity) (hq l)
  have hAn := hChart S rfl U c hn e he heA d A t ht htA hA
  have hOne := hDeriv j μ (Nₗ[S]) hn base d.reference V d.relative
    (constraintLayerVariation U A B) Bf d.curvature d.size s₀ d.isGaugeField
    (fun l hl ν x hx h₁ h₂ => by
      refine ⟨rfl, ?_⟩
      simpa only [Bf, zero_smul, add_zero] using (hAn l hl.le ν x ⟨hx, h₁, h₂⟩).1)
    (fun l hl ρ x hx h₁ h₂ => d.boxBounds l hl ρ x ⟨hx, h₁, h₂⟩)
    (fun l hl => by
      obtain ⟨h₁, h₂, h₃⟩ := d.small l hl
      have he' := h₃.trans (mul_le_of_le_one_right he (hq l))
      exact ⟨h₁, h₂, by linarith, by linarith, by dsimp only [s₀]; positivity, by linarith [hs l]⟩)
    (fun l hl ρ x hx h₁ h₂ => by
      refine ⟨fun z => constraintLayerForm_step U c hn d (A + z • B) hl ⟨hx, h₁, h₂⟩, ?_⟩
      simpa only [Bf, zero_smul, add_zero] using
        constraintLayerVariation_step U c hn d A B hl ⟨hx, h₁, h₂⟩)
    (fun ν x _ _ _ => by
      let y := img (hS S) (base 0) 0 x
      have h : HasDerivAt (fun z : ℂ => A ν y + z • B ν y) (B ν y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (B ν y)).const_add (A ν y)
      change HasDerivAt (fun z : ℂ => aC S • (A ν y + z • B ν y)) (aC S • B ν y) 0
      exact h.const_smul (aC S))
    j le_rfl μ 0 (RB_top S j μ).1 (RB_top S j μ).2.1 (RB_top S j μ).2.2
  have hTop := crd_ef S c.property.1 (initialFine_inLat S c)
  rw [ef_initialFine] at hTop
  change crd S c.scale c.val.2.1 = base j at hTop
  have hImg : img (hS S) (base j) j 0 = crd S j c.val.2.1 :=
    (img_top S j (base j)).trans hTop.symm
  have hComp : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) A := by
    change AnalyticAt ℂ (fun C : Form1 N (SequenceAverages.N0 S) =>
      constraintLayerForm U C j μ (crd S j c.val.2.1)) A
    rw [← hImg]
    exact (hAn j le_rfl μ 0 (RB_top S _ _)).2
  have hLine : HasDerivAt (fun z : ℂ => A + z • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
  have hDer : HasDerivAt
      (fun z : ℂ => remMap S (fun _ => True) logUnit U c (A + z • B))
      (fderiv ℂ (remMap S (fun _ => True) logUnit U c) A B) 0 := by
    have hComp' : HasFDerivAt (remMap S (fun _ => True) logUnit U c)
        (fderiv ℂ (remMap S (fun _ => True) logUnit U c) A) (A + (0 : ℂ) • B) := by
      simpa only [zero_smul, add_zero] using hComp.differentiableAt.hasFDerivAt
    exact hComp'.comp_hasDerivAt 0 hLine
  rw [img_top S j (base j)] at hOne
  change HasDerivAt (fun z : ℂ => constraintLayerForm U (A + z • B) j μ
    (crd S j c.val.2.1)) _ 0 at hDer
  rw [hTop] at hDer
  exact hDer.unique hOne

end

end CoreLean.WalkLocal
