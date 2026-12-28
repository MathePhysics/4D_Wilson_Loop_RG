module

public import CoreLean.MW2f2
public import CoreLean.MW2f3a

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the covariance (W2) of a term `Δ^{(2)}_κ`

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv) (l. 10447): under a gauge transformation `u` with values in `G^c`
which maps an admissible quadruple to an admissible one, the output `w = 𝒯_κ𝔰` is transformed to `Ad_{u(c₋)}w(c)`
((W2) of the family of `𝒯_κ`; the restricted second entry is transformed pointwise), `𝖢^{(2)}(·,·)(c)` is covariant at
the bonds with `c₋ ∈ □̃_0⁰` (`C2_gauge_chart`, the cone conditions holding at `𝐔` and at `𝐔^u` by the smallness of both),
and the trace pairings are invariant under `Ad`; so `Δ^{(2)}_{w^u}(𝐔^u)Ad_uA = Ad_uΔ^{(2)}_w(𝐔)A`.
* `delta2w_gauge`, `secondRest_gauge`, `deltaTerm_cov`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages ConcretePairing WalkBridge WalkLocal
  PartitionUnity SFBounds Transports SmallFieldBlocks AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **`Δ^{(2)}_w` is covariant** at the bonds where it is read: if the cone conditions hold for `V` and `V^u` at the bonds
with `w(c) ≠ 0`, then `Δ^{(2)}_{w^u}(V^u)Ad_uA = Ad_uΔ^{(2)}_w(V)A`, `w^u(c) = Ad_{u_c}w(c)`. -/
lemma delta2w_gauge (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ c, w c ≠ 0 → SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (A : Form1 N (SequenceAverages.N0 S)) :
    delta2w (V.gauge u) (fun c => Ad (SFCov.uC S u c) (w c)) (AdF1 u A) = AdF1 u (delta2w V w A) := by
  have hnd := pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S) (SequenceAverages.a0_pos S)
  set w' : LBond S → Matrix (Fin N) (Fin N) ℂ := fun c => Ad (SFCov.uC S u c) (w c) with hw'
  -- the pairing of the layers is invariant
  have hP : ∀ X Y : Form1 N (SequenceAverages.N0 S),
      pairLB S N w' (C2 S (fun _ => True) logM (V.gauge u) (AdF1 u X) (AdF1 u Y)) =
        pairLB S N w (C2 S (fun _ => True) logM V X Y) := by
    intro X Y
    simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : w c = 0
    · have h0 : w' c = 0 := by simp only [hw', hc, Ad, Units.val_inv_eq_inv_val]; simp
      simp [h0, hc, ntr]
    · obtain ⟨h1, h2⟩ := hg c hc
      rw [C2_gauge_chart V u hn c h1 h2 X Y, hw', SFCov.ntr_Ad_Ad]
  -- the inverse transformation
  set ui : Site (SequenceAverages.N0 S) → GLN := fun x => (u x)⁻¹ with hui
  have hsurj : ∀ Y : Form1 N (SequenceAverages.N0 S), AdF1 u (AdF1 ui Y) = Y := fun Y => by
    funext μ x
    simp only [AdF1, hui, ← Ad_mul, mul_inv_cancel, Ad_one]
  have key : ∀ X : Form1 N (SequenceAverages.N0 S),
      pairForm1 (aC S) (delta2w (V.gauge u) w' (AdF1 u A)) (AdF1 u X) =
        pairForm1 (aC S) (AdF1 u (delta2w V w A)) (AdF1 u X) := by
    intro X
    rw [delta2w_pair_eq, hP, hP, pairForm1_AdF1, delta2w_pair_eq]
  have hsub : delta2w (V.gauge u) w' (AdF1 u A) - AdF1 u (delta2w V w A) = 0 := by
    refine hnd.1 _ fun Y => ?_
    rw [← hsurj Y, map_sub, LinearMap.sub_apply, key, sub_self]
  exact sub_eq_zero.mp hsub

omit [NeZero N] in
/-- The restricted second entry of `Φ^u` is the transformed restricted second entry of `Φ`. -/
lemma secondRest_gauge (β : ℝ) (E : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N)
    (u : Site (SequenceAverages.N0 S) → GLN) :
    secondRest E (Φ.gauge u) = (divKind (N := N) (S := S) β).act u (secondRest E Φ) := by
  refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
    (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_)) <;>
  · by_cases hx : x ∈ E <;> simp [secondRest, divKind, Quad.gauge, hx, Ad, RelativeAverage.AdF]

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **(W2) covariance of a term** under a gauge transformation `u` mapping an admissible quadruple to an admissible one,
if `𝒯_κ` is covariant under `u` at `Φ` and its output vanishes at the bonds with `c₋ ∉ □̃_0⁰`. -/
theorem deltaTerm_cov (hM3 : 3 ≤ S.mM) (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) {G : GaugeGroup N} {cq : ℝ} (hQG : QGood1Small G S cq)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE : cE ≤ cq) (ω : RWalk hD RW) (hfirst : ω.first.2 = 0 ∨ ω.first.2 = RX)
    {KT : Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hvan : ∀ Φ s (c : LBond S), cm c ∉ enl ω.first.1 0 → KT Φ s c = 0)
    (Φ : Quad S N) (u : Site (SequenceAverages.N0 S) → GLN)
    (hcovT : ∀ s, KT (Φ.gauge u) ((divKind (N := N) (S := S) β).act u s) = (dataKind (N := N) S).act u (KT Φ s))
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) ω.X Φ)
    (hadm' : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) ω.X (Φ.gauge u))
    (A : Form1 N (SequenceAverages.N0 S)) :
    deltaTerm ω KT (Φ.gauge u) (AdF1 u A) = AdF1 u (deltaTerm ω KT Φ A) := by
  set E := enl ω.last.1 (ω.last.2 + 4) with hE
  have hq0 : (toDomainsDirichlet S hM hR hD).InD ω.first.1 := (ω.mem _ ω.first_mem).1
  have hΦ0 := qxt_first_small hfirst (ω.adm_cube hadm ω.first_mem)
  have hΦ0' := qxt_first_small hfirst (ω.adm_cube hadm' ω.first_mem)
  set w := KT Φ (secondRest E Φ) with hw
  have hw' : KT (Φ.gauge u) (secondRest E (Φ.gauge u)) = fun c => Ad (SFCov.uC S u c) (w c) := by
    rw [secondRest_gauge β, hcovT]
    funext c
    show Ad (u (BlockFormDirichlet.LayerBump.initialFine S c)) (w c) = Ad (SFCov.uC S u c) (w c)
    rw [uC_initialFine]
  show delta2w (Φ.gauge u).U (KT (Φ.gauge u) (secondRest E (Φ.gauge u))) (AdF1 u A) =
    AdF1 u (delta2w Φ.U w A)
  rw [hw']
  refine delta2w_gauge hn Φ.U u w (fun c hc => ?_) A
  have hcm : cm c ∈ enl ω.first.1 0 := by
    by_contra hcm
    exact hc (hvan Φ _ c hcm)
  exact ⟨qgood1_first hD hM3 hRM2 hQG hcE hq0 hΦ0 c hcm, qgood1_first hD hM3 hRM2 hQG hcE hq0 hΦ0' c hcm⟩

end WalkFamilies
end CoreLean

end
