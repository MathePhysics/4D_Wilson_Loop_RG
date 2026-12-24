module

public import CoreLean.UnitLatticeIVLandau
public import CoreLean.UnitLatticeIVIso
public import CoreLean.RetainedAdmissibleIdentity

@[expose] public section

/-! # `lem:near-data-differences`: the average commutes with the translations

Proof of `lem:near-data-differences`, "Translations": "The average commutes with the translations by the vectors of
`T^{(j)}` (Lemma `lem:average`(iv), for each of the `j` steps), so that `B(c + e) = F_c(τ_eA)`."

The translations are the isometries `(P, t)` with the trivial signed permutation `P = idPerm`: no direction is
reflected, so the cone condition `ConeM` of `Mpow_config_at` holds at every bond (`idPerm_coneM`), and
`P_*U = U(· − t)` (`idPerm_config`). Hence, for translations `t_l` of the levels with `Lt_{l+1} = t_l`,
`Mʲ(U(· − t₀)) = Mʲ(U)(· − t_j)` at every bond (`Mpow_translate`).
On a sequence of domains: for a translation `s` of the fine lattice by a point of `T^{(j)}` and points `p, p'` of
`T^{(j)}` with `p = p' + s`, the average of `U(· − s)` at the level `j` at `p` is that of `U` at `p'`
(`averaged_translate`; the translations of the levels are `levelTrans`, `L·levelTrans_{l+1} = levelTrans_l` by
`up_levelTrans`, `levelTrans_0 = s` by `crd_zero_emb`, and `crd(p) = crd(p') + levelTrans_j` by `levelPoint_iso`).
* `idPerm`, `idPerm_config`, `idPerm_coneM`, `Mpow_translate`, `idPerm_apply`, `idPerm_applyT`, `averaged_translate`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open MultiscaleAverages

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The trivial signed permutation: the translations. -/
def idPerm : SignedPerm := ⟨Equiv.refl _, fun _ => false⟩

/-- `P_*U = U(· − t)` for the translations. -/
theorem idPerm_config {n : ℕ} (t : Site n) (U : Config N n) (ν : Fin 4) (y : Site n) :
    idPerm.config t U ν y = U ν (y - t) := by
  have e : idPerm.inv (y - t) = y - t := by funext μ; simp [inv, sgn, idPerm]
  simp only [config, idPerm, Equiv.refl_symm, Equiv.refl_apply, Bool.false_eq_true, ite_false]
  rw [show (⟨Equiv.refl _, fun _ => false⟩ : SignedPerm) = idPerm from rfl, e]

/-- **The cone condition holds everywhere for the translations**: no direction is reflected. -/
theorem idPerm_coneM (h m k : ℕ) (U : Config N (nn h m k 0)) (t : ∀ j, Site (nn h m k j)) :
    ∀ j κ y, idPerm.ConeM h m k U t j κ y
  | 0, _, _ => trivial
  | j + 1, _, _ => ⟨fun hf => absurd hf Bool.false_ne_true, fun ν z _ => idPerm_coneM h m k U t j ν z⟩

/-- **The averages commute with the translations** (`lem:average`(iv) for each step; `Mpow_config_at` with
`idPerm`): for translations `t_l` of the levels `l ⩽ J` with `Lt_{l+1} = t_l`, `Mʲ(U(· − t₀)) = Mʲ(U)(· − t_j)`. -/
theorem Mpow_translate (h m k : ℕ) (hn : ∀ l, 4 * h + 2 ≤ nn h m k l) (J : ℕ) (hJ : J ≤ k)
    (t : ∀ j, Site (nn h m k j)) (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (j : ℕ) (hj : j ≤ J) (κ : Fin 4) (y : Site (nn h m k j)) :
    Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (fun ν x => U ν (x - t 0)) j κ y =
      Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U j κ (y - t j) := by
  have key := idPerm.Mpow_config_at h m k hn J hJ t ht U j hj κ y (idPerm_coneM h m k U t j κ y)
  have e0 : idPerm.config (t 0) U = fun ν x => U ν (x - t 0) := by
    funext ν x; exact idPerm_config (t 0) U ν x
  rw [e0, idPerm_config] at key
  exact key

theorem idPerm_apply {n : ℕ} (x : Site n) : idPerm.apply x = x := by
  funext ν; simp [apply, sgn, idPerm]

theorem idPerm_applyT {p : ℝ} (z : Tor p) : idPerm.applyT z = z := by
  funext ν; simp [applyT, idPerm]

open RetainedGauge SequenceAverages Lattices in
/-- **The average commutes with the translations by the points of `T^{(j)}`** (see the module documentation): for a
fine point `s` with `ef(s) ∈ T^{(j)}` and points `p, p'` of `T^{(j)}` with `p = p' + ef(s)`,
`M^j(U(· − s))` at `p` is `M^j(U)` at `p'`. -/
theorem averaged_translate (T : Lattices.SeqDom) (hn : ∀ l, 4 * hS T + 2 ≤ nn (hS T) T.mT T.k l)
    (U : Config N (SequenceAverages.N0 T)) {j : ℕ} (hj : j ≤ T.k) (s : Site (SequenceAverages.N0 T))
    (hs : T.ef s ∈ T.TL j) {p p' : Tor (ellT T.L T.mT)} (hp' : p' ∈ T.TL j)
    (hpp : p = p' + T.ef s) (hp : p ∈ T.TL j) (κ : Fin 4) :
    averaged T (fun ν x => U ν (x - s)) j κ (crd T j p) = averaged T U j κ (crd T j p') := by
  set tl : ∀ l, Site (nn (hS T) T.mT T.k l) := fun l => levelTrans T l s with htl
  have ht : ∀ l < j, up (hS T) T.mT T.k l (tl (l + 1)) = tl l := fun l hl => up_levelTrans T hl hj s hs
  have h0 : tl 0 = s := crd_zero_emb T s
  have key := Mpow_translate (N := N) (hS T) T.mT T.k hn j hj tl ht U j le_rfl κ (crd T j p)
  rw [h0] at key
  -- `crd(p) = crd(p') + t_j`
  have hc : crd T j p = crd T j p' + tl j := by
    apply CoreLean.RetainedUnit.levelPoint_injective T hj
    have := idPerm.levelPoint_iso T le_rfl hj s hs (crd T j p')
    rw [idPerm_apply, idPerm_applyT, levelPoint_crd T hj hp'] at this
    rw [this, levelPoint_crd T hj hp, hpp]
  unfold averaged
  rw [key, hc, add_sub_cancel_right]

end SignedPerm
end RetainedSmallField
end CoreLean

end
