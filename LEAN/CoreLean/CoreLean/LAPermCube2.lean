module

public import CoreLean.LAPermBox3
public import CoreLean.LAPermCube1
public import CoreLean.LAKCube9
public import CoreLean.LACubeScale2

@[expose] public section

/-! # `𝖪_{□'} = 𝖪_□` for a cube and its image at real fields

BALABAN_CORE.tex, `lem:permuted-grid-maps`. The box terms of `𝖪_□` and of `𝖪_{□'}` are the integrals of the derivatives of the functions
`F^{Z_τ}` along `r ↦ e^{ia₀(t + rζ_□)𝓗}𝐔` (`cube_real_facts`, here as hypotheses), and the functions of corresponding terms agree at
corresponding configurations (`boxF_cube_grid`). Hence the numbers agree, and so do the sums (`KCube_grid`). The gauges of the two cubes
do not enter.
* `KCube_grid_real`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **`𝖪_{□'} = 𝖪_□` at real fields** (see the module documentation). -/
theorem KCube_grid_real {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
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
      (hF : ∀ (τ : OldTerm G.S) (hτ : InKCube OD (Fin.last G.n) ⟨k, hk⟩ τ),
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, |r| ≤ 1 → ∃ v B, SmallInGauge Q (box G.S G.n τ) τ.scale hτ.2.2.1 rZ
          (expMul (aC G.S) (fun ν y => ((t + r * zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) y : ℝ) : ℂ) • H ν y) C₀) v B) ∧
        boxInt Q (box G.S G.n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h (cubeAp G.S (Fin.last G.n) k Θ H)
            (cubeFieldA G.S Θ (zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩)) H) =
          ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q (box G.S G.n τ) τ.scale hτ.2.2.1 rZ
            (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) (expMul (aC G.S) (fun ν y => ((t + r * zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) y : ℝ) : ℂ) • H ν y) C₀)) 0)
      (hF' : ∀ (τ : OldTerm G.S') (hτ : InKCube OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ τ),
        boxInt (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) hτ.2.2.1 (boxFn E' τ hτ.2.2.1 (cZ' τ hτ.2.2.1)) h'
            (cubeAp G.S' (Fin.last G.n) (imgIdx hmM hvd hdN hdN' k hkX) Θ' H')
            (cubeFieldA G.S' Θ' (zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩)) H') =
          ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF (Q.transport G.S' G.hL hmM hmcS) (box G.S' G.n τ) τ.scale hτ.2.2.1 rZ
            (boxFn E' τ hτ.2.2.1 (cZ' τ hτ.2.2.1)) (expMul (aC G.S') (fun ν y => ((t + r * zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩) y : ℝ) : ℂ) • H' ν y) C₀')) 0),
      KCube (Q.transport G.S' G.hL hmM hmcS) OD' E' β' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ cZ' h' Θ' H' =
        KCube Q OD E β (Fin.last G.n) ⟨k, hk⟩ cZ h Θ H := by
  obtain ⟨a, cr, rr, ha, hcr, hrr, hB⟩ := boxF_cube_grid (hG := hG) hGc hconn R₀ P₀ hP₀
  refine ⟨a, cr, rr, ha, hcr, hrr, ?_⟩
  intro G hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s Y hR k hk hsub hkX hk' OD OD' hNt Q hmcS hSL hSame
    hϱ hM hβd α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' hnn hR27 hΩ2 hL15 β β' hβ C₀ C₀' h H Θ h' H' Θ' hcar rZ hrZ1 hrZ2 hF hF'
  refine KCube_grid hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt Q
    (Q.transport G.S' G.hL hmM hmcS) E E' hβ cZ cZ' h Θ H h' Θ' H' fun τ hτ hτ' => ?_
  have h4 : box G.S G.n τ ⊆ cube4 G.S G.n k := (InKCube.level G.hjk hR27 hΩ2 hL15 hτ).2.2.2
  obtain ⟨hs, hi⟩ := hF τ hτ
  rw [hF' _ hτ', hi]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with r hr
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hr
  refine hB G hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt Q hmcS hSL hSame
    hϱ hM hβd hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE hreg cZ cZ' τ hτ hτ.2.2.1 hτ'.2.2.1 hnn _ _ (fun μ x hx => ?_) hrZ1 hrZ2 (hs t ht r hr)
  obtain ⟨e1, e2, e3⟩ := hcar μ x ⟨h4 hx.1, h4 hx.2⟩
  show expU ((Complex.I * aC G.S') • ((t + r * zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩) (G.τ.map x) : ℝ) : ℂ) • H' (G.τ.σ μ) (G.τ.map x)) *
    C₀' (G.τ.σ μ) (G.τ.map x) = expU ((Complex.I * aC G.S) • ((t + r * zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) x : ℝ) : ℂ) • H μ x) * C₀ μ x
  rw [e1, e2, e3, show aC G.S' = aC G.S from G.aC_eq]

end WGrid
end GridMaps
end CoreLean

end
