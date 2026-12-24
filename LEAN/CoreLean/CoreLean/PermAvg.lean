module

public import CoreLean.PermDeltaS

@[expose] public section

/-! # The multiscale averages under the coordinate permutations

`M(θ_*V)(θc) = M(V)(c)` for the averages along the canonical paths (`avgG_perm`, `lem:average`(iv)); the coarse
sites `Ly` commute with `θ_σ` (`up_perm`), so every level of the averages is carried, `M^j(θ_*U) = θ_*M^j(U)`
(`Mcfg_perm`, `Mpow_perm`).
* `up_perm`, `Mcfg_perm`, `Mpow_perm`. -/

noncomputable section

namespace CoreLean
namespace PermGrid

open AverageHolo MultiscaleAverages

variable {N : ℕ} (σ : Equiv.Perm (Fin 4)) (h m k : ℕ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma up_perm (j : ℕ) (y : Site (nn h m k (j + 1))) : up h m k j (permSite σ y) = permSite σ (up h m k j y) :=
  rfl

/-- **One level of the averages is carried.** -/
lemma Mcfg_perm (inN : GLN → Prop) (log : GLN → Mat) (j : ℕ) (V : Config N (nn h m k j)) :
    Mcfg h m k inN log j (permC σ V) = permC σ (Mcfg h m k inN log j V) := by
  funext κ y
  have e1 : (permC σ (Mcfg h m k inN log j V)) κ y = Mcfg h m k inN log j V (σ.symm κ) (permSite σ.symm y) := by
    simp [permC, act, permB, Config.val]
  rw [e1]
  show avgG inN log (permC σ V) (up h m k j y) κ h (2 * h + 1) =
    avgG inN log V (up h m k j (permSite σ.symm y)) (σ.symm κ) h (2 * h + 1)
  have hy : up h m k j y = permSite σ (up h m k j (permSite σ.symm y)) := by
    rw [up_perm, permSite_symm']
  have hκ : κ = σ (σ.symm κ) := (Equiv.apply_symm_apply σ κ).symm
  rw [hy]
  conv_lhs => rw [hκ]
  exact avgG_perm inN log σ V _ (σ.symm κ) h (2 * h + 1)

/-- **All levels of the averages are carried**: `M^j(θ_*U) = θ_*M^j(U)`. -/
theorem Mpow_perm (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (nn h m k 0)) (j : ℕ) :
    Mpow h m k inN log (permC σ U) j = permC σ (Mpow h m k inN log U j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show Mcfg h m k inN log j (Mpow h m k inN log (permC σ U) j) = permC σ (Mcfg h m k inN log j _)
    rw [ih, Mcfg_perm]

end PermGrid
end CoreLean
