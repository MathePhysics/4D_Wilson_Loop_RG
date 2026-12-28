module

public import CoreLean.StepActMeanW
public import CoreLean.WilsonLoop.Core.CreatedInvariance

@[expose] public section

/-!
# The terms with a mean at a transformed quadruple

`prop:inner-pairs`(iii), (v) (Core, `BALABAN_CORE.tex`): the function `𝖤^ã(X')` of a system of data with a mean at a quadruple which has
for the polymers in `X'` the operators of the transform `q^u` of `q` is the function at `q`, when the potentials of the domains `Y` with `Y'_0 ⊂ X'` satisfy
`𝐕'(Y; Ad_uA) = 𝐕(Y; A)` and the means satisfy `ã' = Ad_uã` at the bonds in `X'`. For `u = 1` this is the locality.

* `ActStep.mcoL_gauge`: the coordinates of the mean; `ActStep.fI_gauge_mean`: the integral of an activity with the source of a mean.
* `ActStep.SameOps`: this property of two quadruples; it holds if they represent the same pair on `X'` (`SamePair.sameOps`), and if they agree on
  the interior of `X'` (`sameOps_of_eqOn`).
* `ActStep.Em_gauge`: the functions `𝖤^ã(X')`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra BlockFormDirichlet

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}

namespace ActStep

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  (hu : ∀ x, u x ∈ G.carrier) {Sb : Set (Bd S n)} {Z₀ : Finset (scaleGrid S n).Idx}

include hu

/-- **The coordinates of the mean** on `S_0`: those of `Ad_ua` are `O_u` applied to those of `a`. -/
theorem mcoL_gauge {a a' : Fd N S n} (hal : ∀ b ∈ S₀ S n Sb Z₀, a b.1 b.2 ∈ G.lieC)
    (ha : ∀ b ∈ S₀ S n Sb Z₀, a' b.1 b.2 = Ad (u (SFCov.ups (hS S) S.mT S.k n b.2)) (a b.1 b.2)) :
    A.mcoL Sb Z₀ a' = cR (adMat hG u (A.u₀ Sb Z₀)) *ᵥ A.mcoL Sb Z₀ a := by
  have hlie : ∀ c ∈ A.u₀ Sb Z₀, A.lif a c ∈ G.lieC := fun c hc => by
    obtain ⟨b, hb, hk⟩ := A.mem_u₀ hc
    rw [A.lif_of_key a hk]; exact hal b hb
  have h1 : cR (adMat hG u (A.u₀ Sb Z₀)) *ᵥ A.mcoL Sb Z₀ a = cco hG (A.u₀ Sb Z₀) (adB u (restrBonds (A.u₀ Sb Z₀) (A.lif a))) := by
    rw [← cvec_cco hG hlie, ← cvec_adMat hG hu, cco_cvec]; rfl
  rw [h1]
  funext i
  obtain ⟨b, hb, hk⟩ := A.mem_u₀ i.1.2
  show ntr (eb hG i.2 * A.lif a' i.1.1) = ntr (eb hG i.2 * Ad (u (LayerBump.initialFine (TT) i.1.1)) (restrBonds (A.u₀ Sb Z₀) (A.lif a) i.1.1))
  have h2 : LayerBump.initialFine (TT) i.1.1 = SFCov.ups (hS S) S.mT S.k n b.2 := by
    rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) i.1.1 (congrArg (fun p => p.1) hk).symm,
      ← show levelPoint S n b.2 = i.1.1.1.2.1 from congrArg (fun p => p.2.1) hk]
    exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le b.2)
  rw [restr_apply, ite_eq_left i.1.2, A.lif_of_key a' hk, A.lif_of_key a hk, ha b hb, h2]

variable {Z : Finset (scaleGrid S (n + 1)).Idx} {q : Quad (TT) N}
  (hq : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm Z) q) (hle : G.carrier ≤ G.complexified)
  (hSb : Sb ⊆ bStarO S n)

include hq hle hSb

/-- **The substitution `A ↦ Ad_uA` in the integral of an activity with the source of a mean.** -/
theorem fI_gauge_mean {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℂ 𝔸] {s : (scaleGrid S (n + 1)).Idx → ℂ}
    (hZ : coarseSet S hj Z₀ ⊆ Z) (hs : ∀ C, C ∉ Z → s C = 0) {a a' : Fd N S n} (hal : ∀ b ∈ S₀ S n Sb Z₀, a b.1 b.2 ∈ G.lieC)
    (ha : ∀ b ∈ S₀ S n Sb Z₀, a' b.1 b.2 = Ad (u (SFCov.ups (hS S) S.mT S.k n b.2)) (a b.1 b.2)) (Φ : Fd N S n → 𝔸) :
    A.fI Sb Z₀ s (q.gauge u) (A.mSrc Sb Z₀ s (q.gauge u) a') Φ =
      A.fI Sb Z₀ s q (A.mSrc Sb Z₀ s q a) fun B => Φ (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) := by
  have hS0 : S₀ S n Sb Z₀ ⊆ bStarO S n := fun b hb => hSb hb.1
  have h1 := symM_orth (adMat_orth hG hu _) (mop_gauge hG hu (A.u₀ Sb Z₀) (A.u₀ Sb Z₀)
    (presLie_tsum hG _ fun ι => presLie_smul hG (A.lieΓ hS0 ι q) _) (A.opΓ_gauge hq hle hu hZ hs hS0))
  have h2 := mop_gauge hG hu (A.u₀ Sb Z₀) (A.u₁ Sb Z₀)
    (presLie_tsum hG _ fun ι => presLie_smul hG (A.lieΓ hSb ι q) _) (A.opΓ_gauge hq hle hu hZ hs hSb)
  have h3 := mop_gauge hG hu (A.u₁ Sb Z₀) (A.uS Sb)
    (presLie_tsum hG _ fun ι => presLie_smul hG (A.lieT hSb ι q) _) (A.opT_gauge hq hle hu hZ hs hSb)
  have h4 : A.Bs Sb Z₀ s (q.gauge u) * cR (adMat hG u (A.uS Sb)) = cR (adMat hG u (A.u₀ Sb Z₀)) * A.Bs Sb Z₀ s q := by
    unfold Bs
    exact (Matrix.mul_assoc _ _ _).trans ((congrArg (_ * ·) h3).trans ((Matrix.mul_assoc _ _ _).symm.trans
      ((congrArg (· * _) h2).trans (Matrix.mul_assoc _ _ _))))
  have h5 : A.mSrc Sb Z₀ s (q.gauge u) a' = cR (adMat hG u (A.u₀ Sb Z₀)) *ᵥ A.mSrc Sb Z₀ s q a := by
    unfold mSrc
    rw [A.mcoL_gauge hu hal ha, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ _) h1
  have h := (adMat_orth hG hu (A.u₀ Sb Z₀)).condI_gam h1 (adMat_orth hG hu (A.uS Sb)) h4 (A.mSrc Sb Z₀ s q a) fun x => Φ (A.fld Sb Z₀ x)
  rw [h5]
  refine h.trans ?_
  unfold fI
  simp only [A.fld_gauge hu]
  rfl

omit hq hu hle hSb

/-- **Two quadruples with the same operators for the polymers in `X'`.** -/
def SameOps (X' : Finset (scaleGrid S (n + 1)).Idx) (q q' : Quad (TT) N) : Prop :=
  ∀ Z ⊆ X', ∀ Z₀ : Finset (scaleGrid S n).Idx, coarseSet S hj Z₀ ⊆ Z → ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, C ∉ Z → s C = 0) →
    ∀ S' : Set (Bd S n), S' ⊆ bStarO S n → A.opΓ S' Z₀ s q' = A.opΓ S' Z₀ s q ∧ A.opT S' Z₀ s q' = A.opT S' Z₀ s q

variable {A}

/-- The operators are the same if the quadruples represent the same pair. -/
theorem SamePair.sameOps (hRX : 32 * S.L ≤ F.RX + 9) {X' : Finset (scaleGrid S (n + 1)).Idx} {q q' : Quad (TT) N} (h : A.SamePair X' q q') :
    A.SameOps X' q q' := fun _ hZ _ hZ₀ _ hs _ hS' =>
  ⟨opΓ_pair hRX (WilsonLoop.SamePair_mono A hZ h) hZ₀ hs hS', opT_pair hRX (WilsonLoop.SamePair_mono A hZ h) hZ₀ hs hS'⟩

/-- The operators are the same if the quadruples agree on the interior of `X'`. -/
theorem sameOps_of_eqOn {X' : Finset (scaleGrid S (n + 1)).Idx} {q q' : Quad (TT) N} (h : q'.EqOn q (A.Zm X')) : A.SameOps X' q q' :=
  fun Z hZ Z₀ hZ₀ s hs S' hS' => by
    obtain ⟨b, hb⟩ := A.famΓ hS'
    obtain ⟨b', hb'⟩ := A.famT hS'
    constructor
    · unfold opΓ
      refine tsum_congr fun ι => ?_
      by_cases hc : A.cf Z₀ s (A.ωΓ S' ι) = 0
      · rw [hc]; exact zero_smul_two _ _
      · rw [hb.local_quad ι _ _ (h.mono ((A.cf_sub Z₀ hZ₀ hs _ hc).trans (Zm_mono A hZ)))]
    · unfold opT
      refine tsum_congr fun ι => ?_
      by_cases hc : A.cf Z₀ s (A.ωT S' ι) = 0
      · rw [hc]; exact zero_smul_two _ _
      · rw [hb'.local_quad ι _ _ (h.mono ((A.cf_sub Z₀ hZ₀ hs _ hc).trans (Zm_mono A hZ)))]

variable (A)

include hu hle hSb

variable {Λ : Finset (scaleGrid S (n + 1)).Idx} {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [NormedAddCommGroup Pr']
  [NormedSpace ℂ Pr'] {𝓛 : Set Pr} {𝓛' : Set Pr'} {κ E₀ ε t : ℝ} {Gm Gm' : Type*}

/-- **The function `𝖤^ã(X')` at `q'` and at `q`**: `q'` has for the polymers in `X'` the operators of `q^u`, the potentials of the domains `Y` with
`Y'_0 ⊂ X'` are equal at `Ad_uB` and `B`, and the means are `Ad_uã` and `ã` at the bonds in `X'`; the constants of the two data may differ. -/
theorem Em_gauge (ht : 0 < t) {E₁ ε₁ t₁ : ℝ} (d₁ : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₁ ε₁ t₁)
    (d₂ : FluctData G S n Λ Sb 𝓛' ℂ Gm' κ E₀ ε t) (hχ : ∀ b, ∀ X ∈ G.lie, ∀ v ∈ G.carrier, d₁.χ b (Ad v X) = d₂.χ b X)
    {l₁ : Pr} {l₂ : Pr'} {X' : Finset (scaleGrid S (n + 1)).Idx}
    (hV : ∀ Y, CoreLean.WalkFamilies.Meets Λ Y → coarseSet S hj Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t,
      d₁.V Y l₁ (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = d₂.V Y l₂ B) {q q' : Quad (TT) N}
    (hq : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm X') q) (hs : A.SameOps X' (q.gauge u) q')
    {a₁ : Pr → Fd N S n} {a₂ : Pr' → Fd N S n}
    (ha : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S (n + 1) X' → levelPoint S n (b.2 + unit _ b.1) ∈ gset S (n + 1) X' →
      a₂ l₂ b.1 b.2 ∈ G.lieC ∧ a₁ l₁ b.1 b.2 = Ad (u (SFCov.ups (hS S) S.mT S.k n b.2)) (a₂ l₂ b.1 b.2)) :
    A.Em d₁ a₁ q' l₁ X' = A.Em d₂ a₂ q l₂ X' := by
  unfold ActStep.Em
  refine congrArg (fun H => TreeGraph.EX (PolymerGrid.incP (polyX Λ X')) Subtype.val H X') (funext fun Z => ?_)
  have hZX : Z.1 ⊆ X' := (Finset.mem_filter.1 Z.2).2
  have hq' := hq.mono (Zm_mono A hZX)
  have hp : d₂.pairs hj ∅ Z.1 = d₁.pairs hj ∅ Z.1 := rfl
  unfold ActStep.actHm ActStep.actHc FluctData.actSum
  rw [hp]
  refine Finset.sum_congr rfl fun p hpm => ?_
  have hZ : coarseSet S hj (d₂.Z0 ∅ p.1 p.2) ⊆ Z.1 := (Finset.mem_filter.1 hpm).2.2.2.2.1
  have hin : ∀ x ∈ gset S n (d₂.Z0 ∅ p.1 p.2), x ∈ gset S (n + 1) X' := fun x hx => by
    obtain ⟨C, hC'⟩ := cubesAt_nonempty (S := S) hj x
    have h1 := (Finset.mem_filter.1 hC').2
    exact Set.mem_iUnion₂.2 ⟨C, hZX (hZ (coarse_of_mem hx h1)), h1⟩
  have hb : ∀ b ∈ S₀ S n Sb (d₂.Z0 ∅ p.1 p.2), _ := fun b hb => ha b hb.1 (hin _ hb.2.1) (hin _ hb.2.2)
  refine congrArg (fun f => (-1 : ℂ) ^ p.2.card • ParamExp.term Finset.univ.toList (Z.1 \ coarseSet S hj (d₂.Z0 ∅ p.1 p.2)) f 0)
    (funext fun s => ?_)
  have h0 : ∀ C, C ∉ Z.1 → A.ext0 (d₂.Z0 ∅ p.1 p.2) Z.1 s C = 0 := A.ext0_zero s
  have e : A.fPair d₁ ∅ Z.1 (d₁.cutF ∅) (fun Z₀ s l' => A.mSrc Sb Z₀ (A.ext0 Z₀ Z.1 s) q' (a₁ l')) q' l₁ p.1 p.2 s =
      A.fPair d₁ ∅ Z.1 (d₁.cutF ∅) (fun Z₀ s l' => A.mSrc Sb Z₀ (A.ext0 Z₀ Z.1 s) (q.gauge u) (a₁ l')) (q.gauge u) l₁ p.1 p.2 s := by
    unfold ActStep.fPair ActStep.fDP fI mSrc Qs Bs
    beta_reduce
    have h0' : ∀ C, C ∉ Z.1 → A.ext0 (d₁.Z0 ∅ p.1 p.2) Z.1 s C = 0 := h0
    have hZ' : coarseSet S hj (d₁.Z0 ∅ p.1 p.2) ⊆ Z.1 := hZ
    rw [(hs _ hZX _ hZ' _ h0' _ hSb).1, (hs _ hZX _ hZ' _ h0' _ ((S₀_sub Sb _).trans hSb)).1, (hs _ hZX _ hZ' _ h0' _ hSb).2]
  rw [e, fPair_eq, fPair_eq]
  exact (A.fI_gauge_mean hu hq' hle hSb hZ h0 (fun b h => (hb b h).1) (fun b h => (hb b h).2) _).trans
    (A.fI_congr _ _ _ fun B hB => WilsonLoop.actTerm_gauge_data hj d₁ d₂ ht hu hχ (fun Y hY hYZ => hV Y hY (hYZ.trans hZX)) hpm B hB)

end ActStep

end WalkFamilies
end CoreLean

end
