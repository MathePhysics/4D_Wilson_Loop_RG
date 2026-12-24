module

public import CoreLean.UnitInverseSums
public import CoreLean.BlockInverseTransfer

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): the local inverse at a given pair, by the gauge transformation `v`

BALABAN_CORE.tex, l. 10763, the last sentences of (i): "The operator `F^U_□` depends on the pair on `□̃^{K_Γ}` only,
where `𝐔₁ = 𝐔^v`, and its terms do not depend on the second entry; … By (W2) for the terms `Γ_ι`, `ι ∈ I^U_□`, the
operator `F^U_□` at the given pair is the conjugate of `F^U_□` at `(𝐔₁, 0)` by the adjoint action of the values of
`v` at the first ends of the bonds, which preserves both norms and, the values of `v` being unitary, commutes with
`Z ↦ Z^*`."

`transfer_inverse_gen` is `transfer_inverse` (`BlockInverseTransfer`) for a family with any exponent, a set `Y` of
sites containing the walks of the terms kept, and a part `C` of the operator which commutes with `Ad_u`, `u ∈ G^c`
(for the unit lattice `x + (1 − π)`): with `w = v^{-1}`, `F(Φ) = Ad_wF(Φ₀)Ad_v` and `Γ = Ad_wΓ₀Ad_v`.
`pos_transfer` carries the positivity `re Σ_{c ∈ T}tr f(c)^*(Ff)(c) ≥ γΣ|f(c)|²` from `F(Φ₀)` to `F(Φ)`, the values of
`v` being unitary. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **The local inverse at a given pair** (the conjugation by the gauge transformation `v`), for a family with any
exponent, terms kept with walks in `Y`, and a part `C` commuting with `Ad_u`, `u ∈ G^c`. -/
theorem transfer_inverse_gen (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (h𝔔U : ∀ q r (Φ Φ' : Quad S N), Φ.U = Φ'.U → (Φ ∈ 𝔔 q r ↔ Φ' ∈ 𝔔 q r))
    (h𝔔loc : ∀ q r (Φ Φ' : Quad S N), Φ.EqOn Φ' (enl q (r + 9)) → (Φ ∈ 𝔔 q r ↔ Φ' ∈ 𝔔 q r))
    {B δ : ℝ} {p : ℤ} (hδ : 0 ≤ δ) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K)
    (hindep : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → K ι Φ = K ι Φ')
    (Y : Set (Site (SequenceAverages.N0 S))) (T : Set (LBond S)) (C P : Dat)
    (hC : ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.complexified) → ∀ f,
      C ((dataKind S).act u f) = (dataKind S).act u (C f))
    (hP : ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.complexified) → ∀ f,
      P ((dataKind S).act u f) = (dataKind S).act u (P f))
    (hPR : ∀ f, P (restrBonds T f) = restrBonds T (P f))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 Y Φ)
    (v : Site (SequenceAverages.N0 S) → GLN) (hv : ∀ x, v x ∈ G.carrier) (hvc : ∀ x, v x ∈ G.complexified)
    (B' : Form1 N (SequenceAverages.N0 S))
    (hB : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → AverageHolo.moveC 1 B' μ x = Φ.U.gauge v μ x)
    (hΦ₀ : Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 B') 0)) (Γ₀ : Dat)
    (h1 : ((restrBonds T).comp (((∑' t : {ι | (ω ι).X ⊆ Y},
        K t.1 (Quad.ofPair (AverageHolo.moveC 1 B') 0)).comp P + C).comp (restrBonds T))).comp Γ₀ = restrBonds T)
    (h2 : Γ₀.comp ((restrBonds T).comp (((∑' t : {ι | (ω ι).X ⊆ Y},
        K t.1 (Quad.ofPair (AverageHolo.moveC 1 B') 0)).comp P + C).comp (restrBonds T))) = restrBonds T)
    (h3 : Γ₀.comp (restrBonds T) = Γ₀) (h4 : (restrBonds T).comp Γ₀ = Γ₀) :
    let F : Dat := (restrBonds T).comp (((∑' t : {ι | (ω ι).X ⊆ Y}, K t.1 Φ).comp P + C).comp (restrBonds T))
    let F₀ : Dat := (restrBonds T).comp (((∑' t : {ι | (ω ι).X ⊆ Y},
        K t.1 (Quad.ofPair (AverageHolo.moveC 1 B') 0)).comp P + C).comp (restrBonds T))
    (∀ g, F g = (dataKind S).act (fun x => (v x)⁻¹) (F₀ ((dataKind S).act v g))) ∧
    ∃ Γ : Dat, Γ = (actL (fun x => (v x)⁻¹)).comp (Γ₀.comp (actL v)) ∧
      F.comp Γ = restrBonds T ∧ Γ.comp F = restrBonds T ∧ Γ.comp (restrBonds T) = Γ ∧
      (restrBonds T).comp Γ = Γ ∧ ∀ (bd : LBond S → LBond S → ℝ), (∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ bd c c' * ‖Z‖) →
        ∀ c c' Z, ‖entry Γ c c' Z‖ ≤ bd c c' * ‖Z‖ := by
  intro F F₀
  set Iq : Set I := {ι | (ω ι).X ⊆ Y} with hIq
  set Φ₀ := Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B') 0 with hΦ₀def
  set w : Site (SequenceAverages.N0 S) → GLN := fun x => (v x)⁻¹ with hw
  have hwG : ∀ x, w x ∈ G.carrier := fun x => G.carrier.inv_mem (hv x)
  have hwc : ∀ x, w x ∈ G.complexified := fun x => G.complexified.inv_mem (hvc x)
  -- the pair `Φ₁` and its gauge transform
  let Φ₁ : Quad S N := ⟨AverageHolo.moveC 1 B', (Φ.gauge v).K, (Φ.gauge v).ψ, (Φ.gauge v).p⟩
  have hEq : Φ.EqOn (Φ₁.gauge w) Y := by
    refine ⟨fun x _ => ?_, fun μ x hx hx' => ⟨?_, ?_⟩, fun μ ν x _ _ _ _ => ?_⟩
    · show Φ.ψ x = Ad (w x) (Ad (v x) (Φ.ψ x))
      rw [Ad_inv_Ad]
    · show Φ.U μ x = w x * AverageHolo.moveC 1 B' μ x * (w (x + unit _ μ))⁻¹
      rw [hB μ x hx hx']
      have h := congrFun (congrFun (RelativeAverage.gauge_gauge_inv Φ.U v) μ) x
      exact h.symm
    · show Φ.p μ x = Ad (w x) (Ad (v x) (Φ.p μ x))
      rw [Ad_inv_Ad]
    · show Φ.K μ ν x = Ad (w x) (Ad (v x) (Φ.K μ ν x))
      rw [Ad_inv_Ad]
  have hadm₁ : Admissible hD RW 𝔔 Y Φ₁ := fun q' r hq' hr _ =>
    (h𝔔U q' r Φ₁ Φ₀ rfl).2 (hΦ₀ q' r hq' hr (Set.subset_univ _))
  have hadm₁w : Admissible hD RW 𝔔 Y (Φ₁.gauge w) := fun q' r hq' hr hsub =>
    (h𝔔loc q' r Φ (Φ₁.gauge w) (hEq.mono hsub)).1 (hΦ q' r hq' hr hsub)
  have hsX : ∀ ι ∈ Iq, (ω ι).X ⊆ Y := fun ι h => h
  -- `F(Φ)∘Ad_w = Ad_w∘F(Φ₀)`
  have hconj : ∀ f, F ((dataKind S).act w f) = (dataKind S).act w (F₀ f) := by
    intro f
    have hloc := trunc_local hK Iq Y hsX Φ (Φ₁.gauge w) hEq
    have hcov := trunc_cov hRM hδ hK Iq Y hsX T Φ₁ w hwc hadm₁ hadm₁w (P f)
    have hind : ∑' t : Iq, K t.1 Φ₁ = ∑' t : Iq, K t.1 Φ₀ := tsum_congr fun t => hindep t.1 Φ₁ Φ₀ rfl
    have hz : restrBonds T (C (restrBonds T ((dataKind S).act w f))) =
        (dataKind S).act w (restrBonds T (C (restrBonds T f))) := by
      rw [restr_act, hC w hwc, restr_act]
    have hPw : P (restrBonds T ((dataKind S).act w f)) = restrBonds T ((dataKind S).act w (P f)) := by
      rw [restr_act, hP w hwc, hPR, restr_act]
    have hsplit : ∀ g : LBond S → Mat, F g = restrBonds T ((∑' t : Iq, K t.1 Φ) (P (restrBonds T g))) +
        restrBonds T (C (restrBonds T g)) := fun g => by
      simp only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]
      rfl
    have hsplit₀ : ∀ g : LBond S → Mat, F₀ g = restrBonds T ((∑' t : Iq, K t.1 Φ₀) (restrBonds T (P g))) +
        restrBonds T (C (restrBonds T g)) := fun g => by
      simp only [F₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add, hPR]
      rfl
    rw [hsplit, hsplit₀, hPw, hloc, hcov, hind, hz, ← actL_apply, ← actL_apply, ← actL_apply, map_add]
  have hF : ∀ g, F g = (dataKind S).act w (F₀ ((dataKind S).act v g)) := fun g => by
    rw [← hconj, act_inv_act]
  refine ⟨hF, (actL w).comp (Γ₀.comp (actL v)), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext1 g
    simp only [ContinuousLinearMap.comp_apply, actL_apply]
    rw [hF, act_act_inv, ← ContinuousLinearMap.comp_apply F₀ Γ₀,
      show F₀.comp Γ₀ = restrBonds T from h1, restr_act, act_inv_act]
  · ext1 g
    simp only [ContinuousLinearMap.comp_apply, actL_apply]
    rw [hF, act_act_inv, ← ContinuousLinearMap.comp_apply Γ₀ F₀,
      show Γ₀.comp F₀ = restrBonds T from h2, restr_act, act_inv_act]
  · ext1 g
    simp only [ContinuousLinearMap.comp_apply, actL_apply]
    rw [← restr_act, ← ContinuousLinearMap.comp_apply Γ₀ (restrBonds T), h3]
  · ext1 g
    simp only [ContinuousLinearMap.comp_apply, actL_apply]
    rw [restr_act, ← ContinuousLinearMap.comp_apply (restrBonds T) Γ₀, h4]
  · intro bd hbd c c' Z
    have e : entry ((actL w).comp (Γ₀.comp (actL v))) c c' Z = Ad (w (cm c)) (entry Γ₀ c c' (Ad (v (cm c')) Z)) := by
      unfold entry
      simp only [ContinuousLinearMap.comp_apply, actL_apply]
      rw [act_single]
      rfl
    rw [e, GaugeGroup.opNorm_Ad (hwG _)]
    have h := hbd c c' (Ad (v (cm c')) Z)
    rwa [GaugeGroup.opNorm_Ad (hv _)] at h

/-- **The positivity is carried by the conjugation** with a unitary-valued `v`: if
`re Σ_{c ∈ T}tr g(c)^*(F₀g)(c) ≥ γΣ_{c ∈ T}|g(c)|²` for the `g` in a class closed under `Ad_v` (here: with values in
`𝔤^c`), the same holds for `F = Ad_{v^{-1}}F₀Ad_v`. -/
theorem pos_transfer (T : Finset (LBond S)) (F F₀ : Dat) (v : Site (SequenceAverages.N0 S) → GLN)
    (hv : ∀ x, v x ∈ G.carrier) (hF : ∀ g, F g = (dataKind S).act (fun x => (v x)⁻¹) (F₀ ((dataKind S).act v g)))
    {γ : ℝ} (P : (LBond S → Mat) → Prop) (hP : ∀ g, P g → P ((dataKind S).act v g))
    (h₀ : ∀ g, P g → γ * ∑ c ∈ T, hs2 (g c) ≤ (∑ c ∈ T, ntr ((g c).conjTranspose * F₀ g c)).re)
    (f : LBond S → Mat) (hf : P f) :
    γ * ∑ c ∈ T, hs2 (f c) ≤ (∑ c ∈ T, ntr ((f c).conjTranspose * F f c)).re := by
  have hu : ∀ c : LBond S, ((v (cm c) : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun c => G.unitary _ (hv _)
  set g := (dataKind S).act v f with hg
  have hgc : ∀ c, g c = Ad (v (cm c)) (f c) := fun c => rfl
  have hs : ∑ c ∈ T, hs2 (g c) = ∑ c ∈ T, hs2 (f c) :=
    Finset.sum_congr rfl fun c _ => by rw [hgc, SFBounds.hs2_Ad_unitary (hu c)]
  have hn : ∑ c ∈ T, ntr ((f c).conjTranspose * F f c) = ∑ c ∈ T, ntr ((g c).conjTranspose * F₀ g c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hF f]
    show ntr ((f c).conjTranspose * Ad ((v (cm c))⁻¹) (F₀ g c)) = _
    rw [SFBounds.ntr_Ad, inv_inv, ← SmallFieldDecay.Ad_conjTranspose (hu c), ← hgc]
  have h := h₀ g (hP f hf)
  rw [hs] at h
  rw [hn]
  exact h

end WalkFamilies
end CoreLean

end
