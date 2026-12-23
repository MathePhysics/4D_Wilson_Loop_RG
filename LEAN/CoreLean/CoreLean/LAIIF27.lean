import CoreLean.LAIIF26
import CoreLean.LABox3
import CoreLean.GridDG14

/-! # The second entry of the critical quadruple and the transported function under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the critical pair and the transports `T` are
carried". For the comparison of the potentials at the transported critical data:
* the form `p = J(𝐔^Y)` on the interior bonds of the support `W ⊂ X̂` (`critP`) is carried: the interior bonds of
  `W` and of `τ(W)` correspond at the sites of `X̂` (`supportBond_map_iff`, `plaqIn_map`, `plaqIn_ofs_map`), and the
  current at an interior bond reads the configuration on the box of the radius `4` (`current_agree`), where the
  configuration of the second setting is that of the first: `critP_map`;
* the function `A^T = Ad_{T(ups z)}A(z)` (`transA`) of `τ_*A` with a transport `T'` which takes the values of `T` at the
  images of the sites of `X̂` is `τ_*A^T`: at a coarse site `τₙz` over `X̂` both are `Ad_{T(ups z)}A(z)`
  (`transportN_τn`, `upN_τn`), and elsewhere both vanish (`transA` of `0` is `0`): `transA_map`.
* `critP_map`, `transA_map_T`, `transA_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex RetainedVariational WalkLocal
  RetainedUnit SequenceOperators PairConcrete LatticePaths MultiscaleAverages RelativeAverage

variable {N : ℕ} [NeZero N] {G : WGrid}

/-- **`p' = τ_*p` for the critical form `p = J(𝐔^Y)` on the interior bonds** (see the module documentation). -/
theorem critP_map {Gg : GaugeGroup N} (hG : Gg.LieInput) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (C : Config N (SequenceAverages.N0 G.T)) (C' : Config N (SequenceAverages.N0 G.T'))
    (hbox : ∀ x ∈ W, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) →
      ofs x w ∈ G.X ∧ ∀ μ, C' μ (G.τ.map (ofs x w)) = C μ (ofs x w))
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    RetainedUnit.critP G.T' hG (G.τ.map '' W) C' μ (G.τ.map x) = RetainedUnit.critP G.T hG W C μ x := by
  have hm1 : ∀ ν (i : Fin 4), |(Pi.single ν (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun ν i => by
    by_cases h : i = ν
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hiff : IsInteriorBond G.T' (G.τ.map '' W) μ (G.τ.map x) ↔ IsInteriorBond G.T W μ x := by
    unfold IsInteriorBond
    rw [supportBond_map_iff hW hx μ]
    refine and_congr_right fun _ => forall_congr' fun ν => imp_congr_right fun _ => ?_
    rw [sub_unit_eq_ofs, sub_unit_eq_ofs, ← G.plaqIn_map hW hx, ← G.plaqIn_ofs_map hW hx (hm1 ν)]
  unfold RetainedUnit.critP
  by_cases h : IsInteriorBond G.T W μ x
  · rw [if_pos (hiff.2 h), if_pos h]
    have h8 := G.eight_lt_N0
    have hA : AgreeOn C C' x (G.τ.map x) 4 := G.τ.agreeOn_of_box hx (hbox x h.1.1) h8.1 h8.2
    rw [show aC G.T' = aC G.T from G.aC_eq]
    exact current_agree hG _ hA μ
  · rw [if_neg (mt hiff.1 h), if_neg h]

/-- **`A^{T'}` of `τ_*A` is `τ_*A^T`**, on the walk sequences (see the module documentation). -/
theorem transA_map_T (Tr : Site (SequenceAverages.N0 G.T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Tr' : Site (SequenceAverages.N0 G.T') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hTr : ∀ x ∈ G.X, Tr' (G.τ.map x) = Tr x) (A : Form1 N (nn (hS G.T) G.T.mT G.T.k G.n)) :
    RetainedUnit.transA G.T' G.n Tr' (G.transportNL A) = G.transportNL (RetainedUnit.transA G.T G.n Tr A) := by
  funext μ z'
  show Ad (Tr' (SFCov.ups (hS G.T') G.T'.mT G.T'.k G.n z')) (G.transportN A μ z') =
    G.transportN (RetainedUnit.transA G.T G.n Tr A) μ z'
  by_cases hex : ∃ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X ∧ G.τn z = z'
  · obtain ⟨z, hz, rfl⟩ := hex
    rw [G.transportN_τn A hz μ, G.transportN_τn _ hz μ]
    have hu : Tr' (SFCov.ups (hS G.T') G.T'.mT G.T'.k G.n (G.τn z)) = Tr (SFCov.ups (hS G.T) G.T.mT G.T.k G.n z) := by
      rw [RetainedUnit.ups_eq_upTo, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo, ← upN_eq_upTo, G.upN_τn hz]
      exact hTr _ hz
    show _ = Ad (Tr (SFCov.ups (hS G.T) G.T.mT G.T.k G.n z)) (A μ z)
    rw [hu]
  · have e1 : G.transportN A μ z' = 0 := by unfold transportN; exact dite_eq_right_iff.2 (fun h => absurd h hex)
    have e2 : G.transportN (RetainedUnit.transA G.T G.n Tr A) μ z' = 0 := by
      unfold transportN; exact dite_eq_right_iff.2 (fun h => absurd h hex)
    rw [e1, e2]
    simp [Ad]

/-- **`A^{T'}` of `τ_*A` is `τ_*A^T`**, in the sequences of the two settings. -/
theorem transA_map (Tr : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Tr' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hTr : ∀ x ∈ G.X, Tr' (G.τ.map x) = Tr x) (A : Form1 N (nn (hS G.S) G.S.mT G.S.k G.n)) :
    RetainedUnit.transA G.S' G.n Tr' (G.transportNL A) = G.transportNL (RetainedUnit.transA G.S G.n Tr A) :=
  transA_map_T Tr Tr' hTr A

end WGrid
end GridMaps
end CoreLean
