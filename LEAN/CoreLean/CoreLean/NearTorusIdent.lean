module

public import CoreLean.PolarisationKernel
public import CoreLean.NearPartition
public import CoreLean.ActionPhi

@[expose] public section

/-! # The coefficients of the torus by translation, and the action as a sum of the action terms

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the torus kernel": "`K_𝕋(x' − x)`", the
coefficient of the bonds `⟨x, x + e_μ⟩`, `⟨x', x' + e_ν⟩` of the torus, and "the action terms" `A(h^{(j)}_z, ·)` of
`eq:base-point-partition`, "whose sum over `z ∈ T^{(j)}` is one".

* `polK_translate`: the coefficients of a family invariant under the isometries of `T^{(j)}`
  (`prop:polarisation`(ii), `lem:action-coefficient`(ii)) depend on the difference of the bonds only:
  `Π(⟨y, y + e_μ⟩, ⟨x + y, x + y + e_ν⟩) = Π_{μν}(x)`, the isometry being the translation by `y` (the trivial signed
  permutation).
* `action_eq_sum`: `A(𝐔) = Σ_{z ∈ T^{(j)}}A(h_z, 𝐔)`, since `A(h, 𝐔)` is linear in `h`, `A(𝐔) = A(1, 𝐔)`, and
  `Σ_zh_z = 1` (`hBase_sum_one`).
* `polK_translate`, `action_eq_sum`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The coefficients depend on the difference of the bonds only.** -/
theorem polK_translate (Pc : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hcoeff : ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
      (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (c c' : LBond (zoneT S Q univ j hj)),
      Pc (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c)
          (P.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj P ht) c') =
        lbSign P (zoneT S Q univ j hj) c * lbSign P (zoneT S Q univ j hj) c' * Pc c c')
    (y x : Site (nn (hS S) S.mT S.k j)) (μ ν : Fin 4) :
    Pc (zoneBond S Q hj y μ) (zoneBond S Q hj (x + y) ν) = polK S Q hj Pc μ ν x := by
  have hε : IsSign (fun _ : Fin 4 => (1 : ℤ)) := fun _ => Or.inl rfl
  have hmem : levelPoint S j y ∈ S.TL j := levelPoint_mem_lattice S hj _
  have hef : S.ef (crd S 0 (levelPoint S j y)) = levelPoint S j y :=
    BlockFormDirichlet.LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S hmem)
  have ht : (zoneT S Q univ j hj).ef (crd S 0 (levelPoint S j y)) ∈ (zoneT S Q univ j hj).TL j := by
    show S.ef (crd S 0 (levelPoint S j y)) ∈ S.TL j
    rw [hef]; exact hmem
  have hlev : SignedPerm.levelTrans S j (crd S 0 (levelPoint S j y)) = y := by
    unfold SignedPerm.levelTrans
    rw [hef, RetainedInteriorStraddling.levelCoordinates S hj]
  have himg : ∀ (z : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4),
      (signPerm (fun _ => (1 : ℤ)) (Equiv.refl _)).bondImg y (κ, z) = (κ, z + y) := fun z κ => by
    unfold SignedPerm.bondImg
    simp only [signPerm, show ¬ ((1 : ℤ) = -1) by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte,
      Equiv.refl_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    simp [SignedPerm.apply, SignedPerm.sgn]
  have h := hcoeff (signPerm (fun _ => (1 : ℤ)) (Equiv.refl _)) ht (zoneBond S Q hj 0 μ) (zoneBond S Q hj x ν)
  rw [lbImg_zoneBond S Q hj _ ht hlev, lbImg_zoneBond S Q hj _ ht hlev, himg, himg, lbSign_signPerm hε,
    lbSign_signPerm hε, zero_add] at h
  unfold polK
  rw [h]
  simp

omit [NeZero N] in
open Classical in
/-- **`A(𝐔) = Σ_{z ∈ T^{(j)}}A(h_z, 𝐔)`.** -/
theorem action_eq_sum {n : ℕ} [NeZero n] {L j : ℕ} (hL : 0 < L) (hMN : L ^ j ∣ n) (h2 : 2 * L ^ j ≤ n)
    (U : Config N n) :
    action U = ∑ z ∈ Finset.univ.filter (fun z : Site n => Blocks.InLat L j z), actionW (hBase L j z) U := by
  classical
  have e : ∀ z, actionW (hBase L j z) U =
      ∑ x, ((hBase L j z x : ℝ) : ℂ) * (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then actionTerm U μ ν x else 0) := by
    intro z
    unfold actionW
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl (fun z _ => e z), Finset.sum_comm]
  unfold action
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  have h := hBase_sum_one hL hMN h2 x
  rw [show (∑ z ∈ Finset.univ.filter (fun z : Site n => Blocks.InLat L j z), ((hBase L j z x : ℝ) : ℂ)) = 1 by
    rw [← Complex.ofReal_sum, h, Complex.ofReal_one], one_mul]

end RetainedSmallField
end CoreLean

end
