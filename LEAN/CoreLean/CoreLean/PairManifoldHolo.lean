module

public import CoreLean.RetainedGaugeFixing
public import CoreLean.WilsonLoop.Core.PairSpaceChart
public import CoreLean.PairTerms9

@[expose] public section

/-! # `lem:pair-terms`(ii): the holomorphy on the manifold of the pairs

BALABAN_CORE.tex, proof of `lem:pair-terms`, "(ii): holomorphy", last step: "Every configuration near `e^{ia₀A'₀}U` in the
complex manifold of the configurations on the bonds of `X` is `e^{ia₀A'}U` with `A'` near `A'₀`, the exponential being a
local biholomorphism at the small matrices (`lem:logarithm`); so both functions are holomorphic on a neighbourhood of `q₀` in
the manifold of the pairs, and hence on the union of these neighbourhoods". The chart is
`WilsonLoop.exists_differentiableOn_eq_of_ofRep` (the logarithm of `G^c`, F212, F604); here it is read in the coordinates
`(A', 𝐉)` of `PairTerms8`.
* `holo_of_coords`: a function of the pairs on `Z` which is holomorphic in the coordinates `(A', 𝐉)` near a representative of
  every pair of `𝔇` is holomorphic on `𝔇`; `pair_terms_holo`: `𝖤^d(X; ·)` and `𝖹(X; ·)` are holomorphic on `𝔓_X`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity RetainedUnit
  RetainedSmallField PairConcrete WalkFamilies MultiscaleAverages RetainedGauge BlockFormDirichlet
  RetainedVariational LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The fine sites of `Z` as a finite set. -/
def finFine (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) : Finset (Site (SequenceAverages.N0 S)) := (fineSet S Z).toFinset

lemma finFine_eq (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) :
    fineSet S Z = Site.cast (rfl : SequenceAverages.N0 S = SequenceAverages.N0 S) ''
      (finFine S Z : Set (Site (SequenceAverages.N0 S))) := by
  have e : (Site.cast (rfl : SequenceAverages.N0 S = SequenceAverages.N0 S)) = id := rfl
  rw [e, image_id, finFine, coe_toFinset]

/-- **A function holomorphic in `(A', 𝐉)` near `(A'₀, 𝐉₀)` is near the pair the restriction to the manifold of a holomorphic
function of the coordinates** (see the module documentation). -/
theorem exists_ambient_of_coords (hGc : IsClosed G.mats) {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    (U : SupportedConfig S (fineSet S Z) N) (hU : ∀ b, U b ∈ G.carrier) (z₀ : PCX hG S Z)
    (hz₀ : ∀ b, ‖aC S • ((z₀.1 b : G.lieCSubmodule hG) : Mat)‖ ≤ 1 / 1024) {f : PairOn (N := N) S Z → ℂ}
    (hf : AnalyticAt ℂ (fun z => f (mkPair hG S U z)) z₀) :
    ∃ V ∈ 𝓝 ((WilsonLoop.pairOnEquiv (finFine_eq S Z)).symm (mkPair hG S U z₀)).toAmbient,
      ∃ F : WilsonLoop.PairOn.Ambient N (finFine S Z) → ℂ, DifferentiableOn ℂ F V ∧
        ∀ p : WilsonLoop.PairOn N (finFine S Z), p.MemComplexified G → p.toAmbient ∈ V →
          f (WilsonLoop.pairOnEquiv (finFine_eq S Z) p) = F p.toAmbient := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have ha0 : aC S ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  let e := WilsonLoop.bondsInEquivOfEq (finFine_eq S Z)
  let U' : WilsonLoop.SupportField G (finFine S Z) := WilsonLoop.SupportField.ofSupportedConfig (finFine_eq S Z) U hU
  have hU' : ∀ b, (U' b : GLN) = U (e b) := fun b => rfl
  have he : ∀ b : XBonds S Z, (e.symm b).1 = b.val := fun b => by
    have h := WilsonLoop.coe_bondsInEquivOfEq_apply (finFine_eq S Z) (e.symm b)
    rw [show WilsonLoop.bondsInEquivOfEq (finFine_eq S Z) (e.symm b) = b from e.apply_symm_apply b] at h
    exact h.symm
  let L : (Form1 N (SequenceAverages.N0 S) × (WilsonLoop.bondsIn (finFine S Z) → Mat)) →L[ℂ] PCX hG S Z :=
    (ContinuousLinearMap.pi fun b : XBonds S Z => (WalkFamilies.projC hG).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) b.val.2).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) b.val.1).comp (ContinuousLinearMap.fst ℂ _ _)))).prod
    (ContinuousLinearMap.pi fun b : XBonds S Z => (WalkFamilies.projC hG).comp ((ContinuousLinearMap.proj (e.symm b)).comp
      (ContinuousLinearMap.snd ℂ _ _)))
  have hL1 : ∀ AJ b, (L AJ).1 b = WalkFamilies.projC hG (AJ.1 b.val.1 b.val.2) := fun _ _ => rfl
  have hL2 : ∀ AJ b, (L AJ).2 b = WalkFamilies.projC hG (AJ.2 (e.symm b)) := fun _ _ => rfl
  -- the pair of the forms `(A, J)`
  have key : ∀ AJ : Form1 N (SequenceAverages.N0 S) × (WilsonLoop.bondsIn (finFine S Z) → Mat),
      (∀ b ∈ WilsonLoop.bondsIn (finFine S Z), AJ.1 b.1 b.2 ∈ G.lieC) → (∀ b, AJ.2 b ∈ G.lieC) →
      WilsonLoop.pairOnEquiv (finFine_eq S Z) (WilsonLoop.PairOn.ofRep (aC S) U' AJ.1 AJ.2) = mkPair hG S U (L AJ) := by
    intro AJ h1 h2
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · show expU ((Complex.I * aC S) • AJ.1 (e.symm b).1.1 (e.symm b).1.2) * (U' (e.symm b) : GLN) =
        expU ((Complex.I * aC S) • (((L AJ).1 b : G.lieCSubmodule hG) : Mat)) * U b
      have h := h1 _ (e.symm b).2
      rw [hU', e.apply_symm_apply, hL1, he b]
      rw [he b] at h
      rw [projC_of_mem hG h]
    · show AJ.2 (e.symm b) = (((L AJ).2 b : G.lieCSubmodule hG) : Mat)
      rw [hL2, projC_of_mem hG (h2 _)]
  -- the centre
  let A₀ : Form1 N (SequenceAverages.N0 S) := formValue S Z fun b => ((z₀.1 b : G.lieCSubmodule hG) : Mat)
  let J₀ : WilsonLoop.bondsIn (finFine S Z) → Mat := fun b => ((z₀.2 (e b) : G.lieCSubmodule hG) : Mat)
  have hA₀v : ∀ b : XBonds S Z, A₀ b.val.1 b.val.2 = ((z₀.1 b : G.lieCSubmodule hG) : Mat) := fun b => formValue_on S _ b.2
  have hA₀m : ∀ b ∈ WilsonLoop.bondsIn (finFine S Z), A₀ b.1 b.2 ∈ G.lieC := fun b _ =>
    formValue_mem (fun b' => (z₀.1 b').2) _ _
  have hJ₀m : ∀ b, J₀ b ∈ G.lieC := fun b => (z₀.2 (e b)).2
  have hL0 : L (A₀, J₀) = z₀ := by
    refine Prod.ext (funext fun b => Subtype.ext ?_) (funext fun b => Subtype.ext ?_)
    · rw [hL1, projC_of_mem hG (by show A₀ b.val.1 b.val.2 ∈ G.lieC; rw [hA₀v]; exact (z₀.1 b).2)]
      exact hA₀v b
    · rw [hL2, projC_of_mem hG (hJ₀m _)]
      show ((z₀.2 (e (e.symm b)) : G.lieCSubmodule hG) : Mat) = _
      rw [e.apply_symm_apply]
  have hA₀s : ∀ b ∈ WilsonLoop.bondsIn (finFine S Z), ‖aC S • A₀ b.1 b.2‖ ≤ 1 / 1024 := fun b hb => by
    have h1 := hz₀ (e ⟨b, hb⟩)
    rw [← hA₀v] at h1
    exact h1
  let g : PCX hG S Z → ℂ := fun z => f (mkPair hG S U z)
  let O : Set (Form1 N (SequenceAverages.N0 S) × (WilsonLoop.bondsIn (finFine S Z) → Mat)) :=
    {AJ | ((∀ b ∈ WilsonLoop.bondsIn (finFine S Z), AJ.1 b.1 b.2 ∈ G.lieC) ∧ ∀ b, AJ.2 b ∈ G.lieC) ∧ AnalyticAt ℂ g (L AJ)}
  have hO : ∀ᶠ AJ in 𝓝 (A₀, J₀), (∀ b ∈ WilsonLoop.bondsIn (finFine S Z), AJ.1 b.1 b.2 ∈ G.lieC) →
      (∀ b, AJ.2 b ∈ G.lieC) → AJ ∈ O := by
    have h1 : ∀ᶠ AJ in 𝓝 (A₀, J₀), AnalyticAt ℂ g (L AJ) :=
      L.continuous.continuousAt.eventually (by rw [hL0]; exact hf.eventually_analyticAt)
    exact h1.mono fun AJ h h2 h3 => ⟨⟨h2, h3⟩, h⟩
  have hfO : DifferentiableOn ℂ (fun AJ => f (WilsonLoop.pairOnEquiv (finFine_eq S Z)
      (WilsonLoop.PairOn.ofRep (aC S) U' AJ.1 AJ.2))) O := by
    have h1 : DifferentiableOn ℂ (fun AJ => g (L AJ)) O := fun AJ h =>
      (h.2.differentiableAt.comp AJ L.differentiableAt).differentiableWithinAt
    exact h1.congr fun AJ h => congrArg f (key AJ h.1.1 h.1.2)
  have hcen : (WilsonLoop.pairOnEquiv (finFine_eq S Z)).symm (mkPair hG S U z₀) = WilsonLoop.PairOn.ofRep (aC S) U' A₀ J₀ := by
    rw [Equiv.symm_apply_eq, key (A₀, J₀) hA₀m hJ₀m, hL0]
  rw [hcen]
  exact WilsonLoop.exists_differentiableOn_eq_of_ofRep (f := fun p => f (WilsonLoop.pairOnEquiv (finFine_eq S Z) p))
    ha0 hA₀m hA₀s hJ₀m hO hfO

/-- **Holomorphy in the coordinates of the representatives is holomorphy on the manifold of the pairs.** -/
theorem holo_of_coords (hGc : IsClosed G.mats) {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))} {f : PairOn (N := N) S Z → ℂ}
    {𝔇 : Set (PairOn (N := N) S Z)}
    (h : ∀ q ∈ 𝔇, ∃ (U : SupportedConfig S (fineSet S Z) N) (z₀ : PCX hG S Z), (∀ b, U b ∈ G.carrier) ∧
      (∀ b, ‖aC S • ((z₀.1 b : G.lieCSubmodule hG) : Mat)‖ ≤ 1 / 1024) ∧ mkPair hG S U z₀ = q ∧
        AnalyticAt ℂ (fun z => f (mkPair hG S U z)) z₀) : HolomorphicOnPairs S G f 𝔇 := by
  refine WilsonLoop.holomorphicOnPairs_of_forall_exists_differentiableOn_toAmbient (finFine_eq S Z) fun q hq => ?_
  obtain ⟨U, z₀, hU, hz₀, rfl, hf⟩ := h q hq
  exact exists_ambient_of_coords hGc U hU z₀ hz₀ hf

/-- **`lem:pair-terms`(ii), the holomorphy**: `𝖤^d(X; ·)` and `𝖹(X; ·)` are holomorphic on `𝔓_X`; the values of the first off
`𝔓_X` do not matter, since `𝔓_X` contains the pairs of the manifold near its pairs. -/
theorem pair_terms_holo (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (hN : 1 ≤ N) (L₀ : ℕ)
    (hL₀ : 28 ≤ L₀) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (P : Setting), P.S.L = L₀ → P.cGam ≤ c₀ → 3 ≤ P.S.R → ∀ (D : DetData P G)
      (X : Set (Tor (ellT P.S.L P.S.mT))), X ⊆ D.Λ → IsLocDomain P.S (P.n + 1) X → X.Nonempty →
      (∀ f : PairOn (N := N) P.S X → ℂ, (∀ q ∈ space hG P X, f q = EdPair hG P D.ω D.K D.Sset X q) →
        HolomorphicOnPairs P.S G f (space hG P X)) ∧
        HolomorphicOnPairs P.S G (ZPair hG P X) (space hG P X) := by
  obtain ⟨c₀, hc₀, H⟩ := (pair_terms hG hGc hconn hN L₀ hL₀).2
  refine ⟨min c₀ (1 / 512), lt_min hc₀ (by norm_num), fun P hPL hcG hR3 D X hXΛ hX hXne => ?_⟩
  obtain ⟨-, H2⟩ := H P hPL (hcG.trans (min_le_left _ _)) hR3 D
  obtain ⟨-, -, -, -, hholo, -⟩ := H2 X hXΛ hX hXne
  have hs : ∀ (q : PairOn (N := N) P.S X) (C : RepC hG P q) (b : XBonds P.S X),
      ‖aC P.S • ((C.coord.1 b : G.lieCSubmodule hG) : Mat)‖ ≤ 1 / 1024 := by
    intro q C b
    have hsp := Lattices.sp_pos (k := P.S.k) P.S.Lpos (P.n + 1)
    have ha := SequenceAverages.a0_pos P.S
    have hL0 : (0 : ℝ) < P.S.L := by exact_mod_cast P.S.Lpos
    have h1 : sp P.S.L P.S.k (P.n + 1) * ‖C.r.A' b‖ ≤ C.α₁ := by
      refine (mul_le_mul_of_nonneg_left ?_ hsp.le).trans C.r.form_sup
      have h := le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 P.S) => q.2 ∈ SequenceOperators.bondsOf (fineSet P.S X) q.1)
        (f := fun q => ‖formValue P.S X C.r.A' q.1 q.2‖) (a := b.val) b.2
      rwa [formValue_on P.S C.r.A' b.2] at h
    have h2 : (P.S.L : ℝ) * a0 P.S ≤ sp P.S.L P.S.k (P.n + 1) := by
      have h3 : sp P.S.L P.S.k 1 ≤ sp P.S.L P.S.k (P.n + 1) := SeqDom.sp_mono P.S (by omega)
      have h4 : sp P.S.L P.S.k 1 = (P.S.L : ℝ) * a0 P.S := by unfold sp a0; rw [pow_one]
      linarith only [h3, h4]
    have h5 : 0 ≤ 4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * C.α₀ := by
      have := P.hBr; have := C.pos₀; positivity
    have h6 := mul_le_mul_of_nonneg_left (P.hcGam.trans (hcG.trans (min_le_right _ _))) hL0.le
    have h7 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (C.r.A' b))
    have h8 : (P.S.L : ℝ) * (a0 P.S * ‖C.r.A' b‖) ≤ P.S.L * (1 / 1024) := by linarith only [C.adm, h1, h5, h6, h7]
    have h9 := le_of_mul_le_mul_left h8 hL0
    show ‖aC P.S • C.r.A' b‖ ≤ 1 / 1024
    rw [norm_smul, show ‖aC P.S‖ = a0 P.S from (Complex.norm_real _).trans (Real.norm_of_nonneg ha.le)]
    exact h9
  constructor
  · refine fun f hf => holo_of_coords (hG := hG) hGc fun q hq => ?_
    obtain ⟨C⟩ := hq
    exact ⟨C.r.U, C.coord, C.r.real_mem, hs q C, mkPair_coord C,
      (hholo q C).2.1.congr ((hholo q C).1.mono fun z hz => (hf _ hz).symm)⟩
  · refine holo_of_coords (hG := hG) hGc fun q hq => ?_
    obtain ⟨C⟩ := hq
    exact ⟨C.r.U, C.coord, C.r.real_mem, hs q C, mkPair_coord C, (hholo q C).2.2⟩

end PairTerms
end CoreLean
