module

public import CoreLean.LAPermCube2
public import CoreLean.LAPermReal
public import CoreLean.CubeCovLine

@[expose] public section

/-! # `𝖪_{□'} = 𝖪_□` for a cube and its image at `𝔤^c`-valued fields

BALABAN_CORE.tex, `lem:permuted-grid-maps`. Both functions are complex differentiable along the lines `z ↦ 𝓗₁ + z𝓗₂`, `|z| < 2`, through the
hermitian parts of the corresponding fields (`fieldLine`), and agree at the real points of the lines (`KCube_grid_real`). By the identity
theorem (`eq_of_real_line`) they agree at `z = i`, which is the point `𝓗`.
* `analytic_line`, `KCube_grid_line`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- A function which is differentiable at the points of the line is analytic along it. -/
lemma analytic_line {n : ℕ} [NeZero n] {f : Form1 N n → ℂ} {H : Form1 N n} (hf : ∀ z : ℂ, ‖z‖ < 2 → DifferentiableAt ℂ f (fieldLine H z)) :
    AnalyticOnNhd ℂ (fun z => f (fieldLine H z)) (Metric.ball 0 2) :=
  DifferentiableOn.analyticOnNhd (fun z hz => by
    have hl : DifferentiableAt ℂ (fun z : ℂ => fieldLine H z) z := by
      unfold fieldLine
      fun_prop
    exact (DifferentiableAt.comp (g := f) (f := fun z : ℂ => fieldLine H z) z (hf z (mem_ball_zero_iff.1 hz)) hl).differentiableWithinAt)
    Metric.isOpen_ball

/-- **`𝖪_{□'} = 𝖪_□` at `𝔤^c`-valued fields** (see the module documentation). -/
theorem KCube_grid_line {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a cr rr : ℝ, 0 < a ∧ 0 < cr ∧ 0 < rr ∧
    ∀ (G : WGrid) (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
      (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
      (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
      (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT)
      (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
      {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X → (∀ b, p.1 b ∈ Gg.carrier) → (∀ b, p.2 b ∈ Gg.lie) →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      (hreg : ∀ j, 1 ≤ j → j ≤ G.n → ∃ (E₀ κ : ℝ) (T : OldFamily (S := G.S) Q j α₀ α₁ E₀ κ)
        (T' : OldFamily (S := G.S') (Q.transport G.S' G.hL hmM hmcS) j α₀ α₁ E₀ κ), E j = T.E ∧ E' j = T'.E ∧ ∀ X, T.dom.set X ⊆ 𝒟 j X)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k),
        ZoneChart G.S' (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) τ.scale hj)
      (hnn : G.τ.σ = 1 ∨ ∀ l, 4 * SequenceAverages.hS G.T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS G.T) G.T.mT G.T.k l)
      (hR27 : 27 ≤ G.S.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hL15 : 15 ≤ G.S.L) {β β' : ℕ → ℝ} (hβ : ∀ j, β' j = β j)
      (C₀ : Config N (SequenceAverages.N0 G.S)) (C₀' : Config N (SequenceAverages.N0 G.S'))
      (h H : Form1 N (SequenceAverages.N0 G.S)) (Θ : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (h' H' : Form1 N (SequenceAverages.N0 G.S')) (Θ' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (hcar : ∀ μ x, x ∈ bondsOf (fineSet G.S (cube4 G.S G.n k)) μ →
        C₀' (G.τ.σ μ) (G.τ.map x) = C₀ μ x ∧ H' (G.τ.σ μ) (G.τ.map x) = H μ x ∧
        zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩) (G.τ.map x) =
          zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) x)
      {rZ : ℝ} (hrZ1 : rZ ≤ rr) (hrZ2 : rZ ≤ cr * min α₀ α₁)
      (hHl : ∀ μ x, H μ x ∈ Gg.lieC) (hHl' : ∀ μ x, H' μ x ∈ Gg.lieC)
      (hD : ∀ z : ℂ, ‖z‖ < 2 → DifferentiableAt ℂ (fun H₁ : Form1 N (SequenceAverages.N0 G.S) =>
        KCube Q OD E β (Fin.last G.n) ⟨k, hk⟩ cZ h Θ H₁) (fieldLine H z))
      (hD' : ∀ z : ℂ, ‖z‖ < 2 → DifferentiableAt ℂ (fun H₁ : Form1 N (SequenceAverages.N0 G.S') =>
        KCube (Q.transport G.S' G.hL hmM hmcS) OD' E' β' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ' h' Θ' H₁) (fieldLine H' z))
      (hF : ∀ t₁ : ℝ, |t₁| < 2 → ∀ (τ : OldTerm G.S) (hτ : InKCube OD (Fin.last G.n) ⟨k, hk⟩ τ),
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, |r| ≤ 1 → ∃ v B, SmallInGauge Q (box G.S G.n τ) τ.scale hτ.2.2.1 rZ
          (expMul (aC G.S) (fun ν y => ((t + r * zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) y : ℝ) : ℂ) • fieldLine H t₁ ν y) C₀) v B) ∧
        boxInt Q (box G.S G.n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h (cubeAp G.S (Fin.last G.n) k Θ (fieldLine H t₁))
            (cubeFieldA G.S Θ (zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩)) (fieldLine H t₁)) =
          ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q (box G.S G.n τ) τ.scale hτ.2.2.1 rZ
            (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) (expMul (aC G.S) (fun ν y => ((t + r * zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) y : ℝ) : ℂ) • fieldLine H t₁ ν y) C₀)) 0)
      (hF' : ∀ t₁ : ℝ, |t₁| < 2 → ∀ (τ : OldTerm G.S') (hτ : InKCube OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ τ),
        boxInt (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) hτ.2.2.1 (boxFn E' τ hτ.2.2.1 (cZ' τ hτ.2.2.1)) h'
            (cubeAp G.S' (Fin.last G.n) (imgIdx hmM hvd hdN hdN' k hkX) Θ' (fieldLine H' t₁))
            (cubeFieldA G.S' Θ' (zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩)) (fieldLine H' t₁)) =
          ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) τ.scale hτ.2.2.1 rZ
            (boxFn E' τ hτ.2.2.1 (cZ' τ hτ.2.2.1)) (expMul (aC G.S') (fun ν y => ((t + r * zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩) y : ℝ) : ℂ) • fieldLine H' t₁ ν y) C₀')) 0),
      KCube (Q.transport G.S' G.hL hmM hmcS) OD' E' β' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ' h' Θ' H' =
        KCube Q OD E β (Fin.last G.n) ⟨k, hk⟩ cZ h Θ H := by
  obtain ⟨a, cr, rr, ha, hcr, hrr, hB⟩ := KCube_grid_real (hG := hG) hGc hconn R₀ P₀ hP₀
  refine ⟨a, cr, rr, ha, hcr, hrr, ?_⟩
  intro G hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s Y hR k hk hsub hkX hk' OD OD' hNt Q hmcS hSL hSame
    hϱ hM hβd α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' hnn hR27 hΩ2 hL15 β β' hβ C₀ C₀' h H Θ h' H' Θ' hcar rZ hrZ1 hrZ2 hHl hHl'
    hD hD' hF hF'
  have key := eq_of_real_line (E := ℂ) (F := ℂ)
    (fun z => KCube (Q.transport G.S' G.hL hmM hmcS) OD' E' β' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ' h' Θ' (fieldLine H' z))
    (fun z => KCube Q OD E β (Fin.last G.n) ⟨k, hk⟩ cZ h Θ (fieldLine H z)) id (by norm_num : (1 : ℝ) < 2)
    (analytic_line hD') (analytic_line hD) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) two_pos] with t ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      exact hB G hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt Q hmcS hSL hSame
        hϱ hM hβd hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' hnn hR27 hΩ2 hL15 hβ C₀ C₀' h (fieldLine H t) Θ h' (fieldLine H' t) Θ'
        (fun μ x hx => ⟨(hcar μ x hx).1, fieldLine_congr (hcar μ x hx).2.1 _, (hcar μ x hx).2.2⟩) hrZ1 hrZ2 (hF t ht) (hF' t ht))
  simp only [id] at key
  rwa [fieldLine_I hG hHl, fieldLine_I hG hHl'] at key

end WGrid
end GridMaps
end CoreLean

end
