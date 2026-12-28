/-
`thm:fluctuation-integral`(ii) of BALABAN_CORE.tex, "The function of the pair": an activity depends on the quadruple through
its configuration and its second entry at the interior bonds of the set `Z^-`.

* `ActStep.opΓ_pair`, `ActStep.opT_pair`: the operators with parameters which vanish off `Z`;
* `ActStep.actHc_pair`, `ActStep.actH_pair`: the activities of `Z`.
-/
module

public import CoreLean.LAJLocal
public import CoreLean.LACritQuad
public import CoreLean.StepActSecond
public import CoreLean.StepActOdd

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid GridMaps

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (hRX : 32 * S.L ≤ F.RX + 9)

lemma zero_smul_two {T : SeqDom} (B B' : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)) :
    (0 : ℂ) • B = (0 : ℂ) • B' := by
  ext f c i j
  simp

lemma isInteriorBond_of_six {T : SeqDom} {W : Set (Site (SequenceAverages.N0 T))} {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T)} (h : SupportCont.Six (LatticePaths.PlaqIn W) μ x) : IsInteriorBond T W μ x := by
  have hs : ∀ {ν y}, LatticePaths.PlaqIn W ν μ y → LatticePaths.PlaqIn W μ ν y := fun h => RetainedSmallField.plaqIn_swap h
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ μ := exists_ne μ
  exact ⟨⟨(h ν hν).1.1, (h ν hν).1.2.2.1⟩, fun ν hν => ⟨hs (h ν hν).1, hs (h ν hν).2⟩⟩

namespace ActStep

omit [NeZero N] A in
/-- **Admissibility for `𝔔_ΓX` on `W` depends only on the quadruple on `W`.** -/
theorem admissible_eqOn {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (T.IsWide ΩD)] {RW' : ℕ} {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ}
    {RW n : ℕ} {cGam' γ β : ℝ} {W : Set (Site (SequenceAverages.N0 T))} {Φ Φ' : Quad T N}
    (h : Admissible hD RW' (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) W Φ)
    (hE : Φ'.EqOn Φ W) :
    Admissible hD RW' (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) W Φ' :=
  fun q r hq hr hsub => GridMaps.QGamXT_corr (S := T) (S' := T) rfl rfl G ccube cE RX cGam RW n cGam' γ β q q r rfl
    ⟨1, id, fun _ hy => hy, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ Φ Φ' (hE.mono hsub) (h q r hq hr hsub)

/-- **Two quadruples which represent the same pair on `Z^-`**: of the core, admissible on `Z^-`, with the same configuration
on the bonds of `Z^-` and the same second entry at its interior bonds. -/
structure SamePair (Z : Finset (scaleGrid S (n + 1)).Idx) (q q' : Quad (TT) N) : Prop where
  ok : VOk G q
  ok' : VOk G q'
  adm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm Z) q
  adm' : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm Z) q'
  U_eq : ∀ μ x, x ∈ A.Zm Z → x + unit _ μ ∈ A.Zm Z → q'.U μ x = q.U μ x
  J_eq : JAgree (A.Zm Z) q q'

variable {A} {Z : Finset (scaleGrid S (n + 1)).Idx} {q q' : Quad (TT) N} (h : A.SamePair Z q q')
  {Z₀ : Finset (scaleGrid S n).Idx} (hZ : coarseSet S hj Z₀ ⊆ Z) {s : (scaleGrid S (n + 1)).Idx → ℂ}
  (hs : ∀ C, C ∉ Z → s C = 0)

omit hRX in
include h in
/-- The quadruple with the configuration of `q` and the forms of `q'`. -/
lemma SamePair.mid : (⟨q.U, q'.K, q'.ψ, q'.p⟩ : Quad (TT) N).EqOn q' (A.Zm Z) ∧
    VOk G (⟨q.U, q'.K, q'.ψ, q'.p⟩ : Quad (TT) N) ∧ JAgree (A.Zm Z) q ⟨q.U, q'.K, q'.ψ, q'.p⟩ := by
  refine ⟨⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨(h.U_eq μ x h1 h2).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩,
    ⟨h.ok.1, h.ok'.2⟩, fun μ x hx => ?_⟩
  refine Eq.trans ?_ (h.J_eq μ x hx)
  have hI : IsInteriorBond (TT) (A.Zm Z) μ x := isInteriorBond_of_six hx
  exact quadJ_congr_interior (Φ := q') (Φ' := ⟨q.U, q'.K, q'.ψ, q'.p⟩) hI (fun ν y h1 h2 => (h.U_eq ν y h1 h2).symm)
    rfl rfl rfl

include hRX h hZ hs

theorem opΓ_pair {Sb : Set (Bd S n)} (hSb : Sb ⊆ bStarO S n) : A.opΓ Sb Z₀ s q' = A.opΓ Sb Z₀ s q := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  obtain ⟨m1, m2, m3⟩ := h.mid
  unfold opΓ
  refine tsum_congr fun ι => ?_
  by_cases hc : A.cf Z₀ s (A.ωΓ Sb ι) = 0
  · rw [hc]
    exact zero_smul_two _ _
  · have hX := A.cf_sub Z₀ hZ hs _ hc
    rw [← hb.local_quad ι _ _ (m1.mono hX), A.seΓ Sb hRX ι q _ h.ok m2 (h.adm.mono hX)
      ((admissible_eqOn h.adm' m1).mono hX) rfl (m3.mono hX)]

theorem opT_pair {Sb : Set (Bd S n)} (hSb : Sb ⊆ bStarO S n) : A.opT Sb Z₀ s q' = A.opT Sb Z₀ s q := by
  obtain ⟨b, hb⟩ := A.famT hSb
  obtain ⟨m1, m2, m3⟩ := h.mid
  unfold opT
  refine tsum_congr fun ι => ?_
  by_cases hc : A.cf Z₀ s (A.ωT Sb ι) = 0
  · rw [hc]
    exact zero_smul_two _ _
  · have hX := A.cf_sub Z₀ hZ hs _ hc
    rw [← hb.local_quad ι _ _ (m1.mono hX), A.seT Sb hRX ι q _ h.ok m2 (h.adm.mono hX)
      ((admissible_eqOn h.adm' m1).mono hX) rfl (m3.mono hX)]

omit hs hZ

variable {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr']
  {𝓛 : Set Pr} {𝓛' : Set Pr'} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] {Gm Gm' : Type*} {κ E₀ εV t : ℝ}

/-- **The activity of `Z` is the same at two quadruples which represent the same pair on `Z^-`.** -/
theorem actH_pair (hSb : Sb ⊆ bStarO S n) (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (𝔊' : Finset Gm) (l : Pr) :
    A.actH d 𝔊' Z q' l = A.actH d 𝔊' Z q l := by
  unfold ActStep.actH ActStep.actHc FluctData.actSum
  refine Finset.sum_congr rfl fun p hp => ?_
  have hZ : coarseSet S hj (d.Z0 𝔊' p.1 p.2) ⊆ Z := (Finset.mem_filter.1 hp).2.2.2.2.1
  have e : A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) q' l p.1 p.2 =
      A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) q l p.1 p.2 := funext fun s => by
    have hs : ∀ C, C ∉ Z → A.ext0 (d.Z0 𝔊' p.1 p.2) Z s C = 0 := A.ext0_zero s
    unfold ActStep.fPair ActStep.fDP fI Qs Bs
    rw [opΓ_pair hRX h hZ hs hSb, opΓ_pair hRX h hZ hs ((S₀_sub Sb _).trans hSb), opT_pair hRX h hZ hs hSb]
  rw [e]

/-- **The activities of `Z` for two data without parameters in common** at two quadruples which represent the same pair on
`Z^-`, when the integrands agree. -/
theorem actH_pair_two (hSb : Sb ⊆ bStarO S n) (d₁ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (d₂ : FluctData G S n Λ Sb 𝓛' 𝔸 Gm' κ E₀ εV t)
    {𝔊₁ : Finset Gm} {𝔊₂ : Finset Gm'} (hY : d₁.Y0 𝔊₁ = d₂.Y0 𝔊₂) {l₁ : Pr} {l₂ : Pr'}
    (hd : ∀ p ∈ d₁.pairs hj 𝔊₁ Z, ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) →
      d₁.actTerm 𝔊₁ l₁ p.1 (d₁.cutF 𝔊₁ p.1 p.2) B = d₂.actTerm 𝔊₂ l₂ p.1 (d₂.cutF 𝔊₂ p.1 p.2) B) :
    A.actH d₁ 𝔊₁ Z q l₁ = A.actH d₂ 𝔊₂ Z q' l₂ :=
  (actH_congr_two A d₁ d₂ hY Z q hd).trans (actH_pair hRX h hSb d₂ 𝔊₂ l₂).symm

end ActStep

end WalkFamilies
end CoreLean
