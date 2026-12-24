module

public import CoreLean.BlockInverseRefInst

@[expose] public section

/-! # `lem:block-inverse-walks`, (P5): the local inverse at a given pair

BALABAN_CORE.tex, l. 10333 (last sentences of (i)). Let `Φ` be admissible on `Y = □̃^{32L}`, and `e^{ia₀𝐁} = 𝐔^v` on the
bonds of `Y` with `v` valued in `G` (`block_extension`(a)). With `w = v^{-1}` and `Φ₁ = (e^{ia₀𝐁}, Ad_v(K, ψ, p))`, the
gauge transform `Φ₁^w` agrees with `Φ` on `Y`, so the terms `𝒴_ι`, `ι ∈ I_□`, at `Φ` are those at `Φ₁^w` (W2, locality),
which are the conjugates by `Ad_w` of those at `Φ₁` (W2, covariance, `trunc_cov`), and these equal the terms at
`Φ₀ = (e^{ia₀𝐁}, 0)` (independence of the second entry). The complement terms commute with `Ad_w` (`zsum_act`). Hence
`F_□(Φ) = Ad_w F_□(Φ₀) Ad_v`, and `Γ_□(Φ) = Ad_w Γ_□(Φ₀) Ad_v` is its inverse on the functions on `S_□`, with the same
entry bounds, `Ad` by `G` preserving the operator norm (`transfer_inverse`). The admissibility of `Φ₁` and `Φ₁^w` follows
from that of `Φ₀` and of `Φ` when the membership of `𝔔` depends on the configuration only and is local (as for `𝔔_u`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

lemma act_inv_act (u : Site (SequenceAverages.N0 S) → GLN) (f : LBond S → Mat) :
    (dataKind S).act (fun x => (u x)⁻¹) ((dataKind S).act u f) = f := by
  funext c
  simp only [dataKind, Ad_inv_Ad]

lemma act_act_inv (u : Site (SequenceAverages.N0 S) → GLN) (f : LBond S → Mat) :
    (dataKind S).act u ((dataKind S).act (fun x => (u x)⁻¹) f) = f := by
  funext c
  simp only [dataKind]
  have h := Ad_inv_Ad ((u (cm c))⁻¹) (f c)
  rwa [inv_inv] at h

lemma act_single (u : Site (SequenceAverages.N0 S) → GLN) (c' : LBond S) (Z : Mat) :
    (dataKind S).act u (Pi.single c' Z) = Pi.single c' (Ad (u (cm c')) Z) := by
  funext b
  simp only [dataKind]
  by_cases h : b = c'
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    simp [Ad]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **The complement terms commute with `Ad_u`**, `u ∈ G^c`. -/
lemma zsum_act (m : ℝ) (hD : GridDirichlet S hM hR ΩD) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, u x ∈ G.complexified) (f : LBond S → Mat) :
    zsum hG m hD ((dataKind S).act u f) = (dataKind S).act u (zsum hG m hD f) := by
  funext c
  simp only [zsum, ContinuousLinearMap.sum_apply, Finset.sum_apply, dataKind, zop_apply]
  rw [Ad_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [piProj_Ad hG (hu _), ← Ad_sub, Ad_smul]

/-- **The local inverse at a given pair** (P5): conjugation of the inverse at `(e^{ia₀𝐁}, 0)` by the gauge
transformation `v` of `block_extension`(a). -/
theorem transfer_inverse (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} (hRM : S.L ≤ S.R * S.L ^ S.mM) (m : ℝ)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (h𝔔U : ∀ q r (Φ Φ' : Quad S N), Φ.U = Φ'.U → (Φ ∈ 𝔔 q r ↔ Φ' ∈ 𝔔 q r))
    (h𝔔loc : ∀ q r (Φ Φ' : Quad S N), Φ.EqOn Φ' (enl q (r + 9)) → (Φ ∈ 𝔔 q r ↔ Φ' ∈ 𝔔 q r))
    {CY δY : ℝ} (hδY : 0 ≤ δY) {I : Type} {ωY : I → RWalk hD RW} {bY : I → ℝ}
    {KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CY 2 δY ωY bY KY)
    (hindep : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ')
    (q : Cube S hM hR) (T : Set (LBond S)) (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 (enl q (32 * S.L)) Φ)
    (v : Site (SequenceAverages.N0 S) → GLN) (hv : ∀ x, v x ∈ G.carrier) (hvc : ∀ x, v x ∈ G.complexified)
    (B : Form1 N (SequenceAverages.N0 S))
    (hB : ∀ μ x, x ∈ enl q (32 * S.L) → x + unit _ μ ∈ enl q (32 * S.L) →
      AverageHolo.moveC 1 B μ x = Φ.U.gauge v μ x)
    (hΦ₀ : Admissible hD RW 𝔔 Set.univ (Quad.ofPair (AverageHolo.moveC 1 B) 0)) (Γ₀ : Dat)
    (h1 : ((restrBonds T).comp (((∑' t : {ι | (ωY ι).X ⊆ enl q (32 * S.L)},
        KY t.1 (Quad.ofPair (AverageHolo.moveC 1 B) 0)) + zsum hG m hD).comp (restrBonds T))).comp Γ₀ = restrBonds T)
    (h2 : Γ₀.comp ((restrBonds T).comp (((∑' t : {ι | (ωY ι).X ⊆ enl q (32 * S.L)},
        KY t.1 (Quad.ofPair (AverageHolo.moveC 1 B) 0)) + zsum hG m hD).comp (restrBonds T))) = restrBonds T)
    (h3 : Γ₀.comp (restrBonds T) = Γ₀) (h4 : (restrBonds T).comp Γ₀ = Γ₀) :
    let F : Dat := (restrBonds T).comp (((∑' t : {ι | (ωY ι).X ⊆ enl q (32 * S.L)}, KY t.1 Φ) +
      zsum hG m hD).comp (restrBonds T))
    ∃ Γ : Dat, F.comp Γ = restrBonds T ∧ Γ.comp F = restrBonds T ∧ Γ.comp (restrBonds T) = Γ ∧
      (restrBonds T).comp Γ = Γ ∧ ∀ (b : LBond S → LBond S → ℝ), (∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ b c c' * ‖Z‖) →
        ∀ c c' Z, ‖entry Γ c c' Z‖ ≤ b c c' * ‖Z‖ := by
  intro F
  set Y := enl q (32 * S.L) with hY'
  set Iq : Set I := {ι | (ωY ι).X ⊆ Y} with hIq
  set Φ₀ := Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B) 0 with hΦ₀def
  set w : Site (SequenceAverages.N0 S) → GLN := fun x => (v x)⁻¹ with hw
  have hwG : ∀ x, w x ∈ G.carrier := fun x => G.carrier.inv_mem (hv x)
  have hwc : ∀ x, w x ∈ G.complexified := fun x => G.complexified.inv_mem (hvc x)
  -- the pair `Φ₁` and its gauge transform
  let Φ₁ : Quad S N := ⟨AverageHolo.moveC 1 B, (Φ.gauge v).K, (Φ.gauge v).ψ, (Φ.gauge v).p⟩
  have hEq : Φ.EqOn (Φ₁.gauge w) Y := by
    refine ⟨fun x _ => ?_, fun μ x hx hx' => ⟨?_, ?_⟩, fun μ ν x _ _ _ _ => ?_⟩
    · show Φ.ψ x = Ad (w x) (Ad (v x) (Φ.ψ x))
      rw [Ad_inv_Ad]
    · show Φ.U μ x = w x * AverageHolo.moveC 1 B μ x * (w (x + unit _ μ))⁻¹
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
  have hsX : ∀ ι ∈ Iq, (ωY ι).X ⊆ Y := fun ι h => h
  -- `F(Φ)∘Ad_w = Ad_w∘F(Φ₀)`
  let F₀ : Dat := (restrBonds T).comp (((∑' t : Iq, KY t.1 Φ₀) + zsum hG m hD).comp (restrBonds T))
  have hconj : ∀ f, F ((dataKind S).act w f) = (dataKind S).act w (F₀ f) := by
    intro f
    have hloc := trunc_local hY Iq Y hsX Φ (Φ₁.gauge w) hEq
    have hcov := trunc_cov hRM hδY hY Iq Y hsX T Φ₁ w hwc hadm₁ hadm₁w f
    have hind : ∑' t : Iq, KY t.1 Φ₁ = ∑' t : Iq, KY t.1 Φ₀ := tsum_congr fun t => hindep t.1 Φ₁ Φ₀ rfl
    have hz : restrBonds T (zsum hG m hD (restrBonds T ((dataKind S).act w f))) =
        (dataKind S).act w (restrBonds T (zsum hG m hD (restrBonds T f))) := by
      rw [restr_act, zsum_act hG m hD w hwc, restr_act]
    have hsplit : ∀ g : LBond S → Mat, F g = restrBonds T ((∑' t : Iq, KY t.1 Φ) (restrBonds T g)) +
        restrBonds T (zsum hG m hD (restrBonds T g)) := fun g => by
      simp only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]
      rfl
    have hsplit₀ : ∀ g : LBond S → Mat, F₀ g = restrBonds T ((∑' t : Iq, KY t.1 Φ₀) (restrBonds T g)) +
        restrBonds T (zsum hG m hD (restrBonds T g)) := fun g => by
      simp only [F₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]
    rw [hsplit, hsplit₀, hloc, hcov, hind, hz, ← actL_apply, ← actL_apply, ← actL_apply, map_add]
  have hF : ∀ g, F g = (dataKind S).act w (F₀ ((dataKind S).act v g)) := fun g => by
    rw [← hconj, act_inv_act]
  have hrw : ∀ g, restrBonds T ((dataKind S).act w ((dataKind S).act v g)) = restrBonds T g := fun g => by
    rw [act_inv_act]
  refine ⟨(actL w).comp (Γ₀.comp (actL v)), ?_, ?_, ?_, ?_, ?_⟩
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
  · intro b hb c c' Z
    have e : entry ((actL w).comp (Γ₀.comp (actL v))) c c' Z = Ad (w (cm c)) (entry Γ₀ c c' (Ad (v (cm c')) Z)) := by
      unfold entry
      simp only [ContinuousLinearMap.comp_apply, actL_apply]
      rw [act_single]
      rfl
    rw [e, GaugeGroup.opNorm_Ad (hwG _)]
    have h := hb c c' (Ad (v (cm c')) Z)
    rwa [GaugeGroup.opNorm_Ad (hv _)] at h

end WalkFamilies
end CoreLean

end
