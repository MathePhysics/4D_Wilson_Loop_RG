module

public import CoreLean.WilsonLoop.Core.InnerPairs
public import CoreLean.WilsonLoop.Core.UncutWalks

@[expose] public section

/-!
# The terms of the inner integral away from the outer field

Core, the proof of `thm:step-density`, "The boundary terms vanish away from `Z_{n+1}`": where the outer field vanishes near `X'`, the mean `ã` and the potentials
of the tail vanish for the polymers in `X'`, and `𝖤^ã(X')` is the function `eq:polymer-logarithm` of the activities with the mean `0`, for every data which have the
same cut-offs and whose potentials agree at the domains `Y` with `Y'_0 ⊂ X'`.

* `ActStep.tailPot_eq_zero`: the potentials of the tail; the mean vanishes by `ActStep.localMean_eq_zero`.
* `ActStep.innerE_eq_Em_zero`: the function `𝖤^ã(X')`.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid
open CoreLean.WilsonLoop (cubeSet)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- The trivial gauge transformation of a quadruple. -/
theorem Quad.gauge_one {T : SeqDom} (q : Quad T N) : q.gauge (fun _ => 1) = q := by
  obtain ⟨U, K, ψ, p⟩ := q
  have h1 : U.gauge (fun _ => 1) = U := funext fun μ => funext fun x => by simp [Config.gauge]
  have h2 : RelativeAverage.AdF (fun _ => 1) p = p := funext fun μ => funext fun x => Ad_one (p μ x)
  unfold Quad.gauge
  rw [h1, h2]
  simp only [Ad_one]

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}

namespace ActStep

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {r : ℝ}

/-- **The potentials of the tail vanish** at a domain at whose bonds the outer field vanishes. -/
theorem tailPot_eq_zero (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {Y : Finset A.cubes.Idx} {Φ : Quad (TT) N} (hΦ : A.AdmOn Y Φ)
    (fi : LBond (TT) → Matrix (Fin N) (Fin N) ℂ) {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ c, cm c ∈ cubeSet A.cubes Y → f c = 0) :
    A.tailPot Sb r Y Φ fi f = 0 := by
  rw [A.tailPot_congr hγr hSb hΦ (Quad.EqOn.refl Φ _) (fun _ _ => rfl) (f' := 0) fun c hc => hf c hc.1]
  have h2 : walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ 0 = 0 := by
    unfold walkPot
    simp only [map_zero, tsum_zero]
  refine neg_eq_zero.2 (Finset.sum_eq_zero fun c _ => ?_)
  beta_reduce
  rw [h2, Pi.zero_apply, mul_zero, ntr, Matrix.trace_zero, mul_zero]

variable {A} {X X' : Finset (scaleGrid S (n + 1)).Idx} {CA t T₂ η : ℝ} {U : Config N (SequenceAverages.N0 (TT))}
  {w : Pr → QuadCoord hG (S := TT)} {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- **The function `𝖤^ã(X')` away from the outer field** (Core, the proof of `thm:step-density`): if the outer field vanishes on `X'^{(r)}`, it is the function
`𝖤(X')` with the mean `0` of every data `d` with the cut-offs of the sets `{‖X‖ < t}`, whose potentials at the domains `Y` with `Y'_0 ⊂ X'` are `𝐕°`. -/
theorem innerE_eq_Em_zero {Pr' : Type*} [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛' : Set Pr'} {Gm : Type*} (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hle : G.carrier ≤ G.complexified) (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) (h : A.IsInnerSystem Sb r X 𝓛 CA t T₂ η U w f) (hX : X' ⊆ X)
    {κ E₀ ε : ℝ} (ht : 0 < t) {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (hP : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV Sb r X U w f V))
    {E₂ ε₂ t₂ : ℝ} (ht₂ : 0 < t₂) (d : FluctData G S n Λ Sb 𝓛' ℂ Gm κ E₂ ε₂ t₂) (hχ : ∀ b, ∀ Y ∈ G.lie, (if ‖Y‖ < t then (1 : ℝ) else 0) = d.χ b Y)
    {l : Pr} (hl : l ∈ 𝓛) {l' : Pr'} (hf : ∀ c, cm c ∈ A.nearX Sb r X' → f l c = 0)
    (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t₂, V Y l B = d.V Y l' B) :
    A.innerE Sb r X U w f ht hP l X' = A.Em d (fun _ => 0) (pt hG U (w l)) l' X' := by
  have hq := (h.adm_one hCA hl).mono (Zm_mono A hX)
  refine A.Em_gauge (u := fun _ => 1) (fun _ => G.carrier.one_mem) hle hSb ht₂ (potData ht hP) d (fun b Y hY v hv => ?_) (fun Y hY hYX B hB => ?_) hq
    (sameOps_of_eqOn (by rw [Quad.gauge_one]; exact Quad.EqOn.refl _ _)) fun b hb h1 h2 => ?_
  · refine Eq.trans ?_ (hχ b Y hY)
    show (if ‖Ad v Y‖ < t then (1 : ℝ) else 0) = if ‖Y‖ < t then 1 else 0
    rw [GaugeGroup.opNorm_Ad hv]
  · have hYs := A.cubeSet_subset_Zm hYX
    have h1 : RelativeAverage.AdF ((fun _ => 1) ∘ SFCov.ups (hS S) S.mT S.k n) B = B := funext fun μ => funext fun x => Ad_one (B μ x)
    show V Y l _ + A.tailV Sb r X U w f Y l _ = _
    refine (congrArg₂ (· + ·) ((congrArg (V Y l) h1).trans (hV Y hY.1 hYX B hB)) ((ite_eq_left (hYX.trans hX)).trans ?_)).trans (add_zero _)
    exact A.tailPot_eq_zero hγr hSb (hq.mono hYs) _ fun c hc => hf c (hYs.trans subset_union_left hc)
  · refine ⟨G.lie_subset_lieC G.zero_mem_lie, Eq.trans ?_ (Ad_one _).symm⟩
    have hb' : b ∈ bdsIn Sb X' := ⟨hb, h1, h2⟩
    rcases A.meanFd_cases (r := r) hSb X (pt hG U (w l)) (f l) b with ⟨hb₂, c, hc, e₂⟩ | ⟨-, e₂⟩
    · refine e₂.trans (A.localMean_eq_zero hγr hSb (h.adm_mean l hl b hb₂ c hc) fun c' _ hc' => hf c' (Or.inr ⟨b, ⟨hb', hb₂.2⟩, c, hc, hc'⟩))
    · exact e₂

end ActStep

end WalkFamilies
end CoreLean

end
