module

public import CoreLean.LocalUnitsUnits
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:vertex-walks`(ii): the source `θ` of the gauge part of the vertex

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10203–10213). For `0`-forms `λ₂` and `1`-forms `A₂`, `θ(A₂, λ₂)` is
the `0`-form with `⟨λ₁, θ(A₂, λ₂)⟩ = ⟨Ξ(λ₁; A₂, λ₂), 𝐉⟩` for all `λ₁`. Two expressions of it are used:
* `thetaJ`: `Σ_μ[X_μ, 𝐉_μ] + D^*([Y, 𝐉])` with `X_μ = 2iA₂ - iD_μλ₂`, `Y_μ = iaA₂ + iλ₂` (`pair_XiW`), which is linear in
  `(A₂, λ₂)` (`thetaJL`) and depends on the second entry through `𝐉` only; it is `currentVertexSource` at `(A, λ_A)`;
* `thetaK`: `-iΔ_𝐔[ψ, λ₂] + k₀ + D^*k`, with the forms `k₀`, `k_μ` of `eq:vertex-weak`, which contain no difference of
  `K` or `ψ` (`eq:vertex-theta`).
For `𝐉 = D^*K + Dψ + p` with an antisymmetric `K` the two agree (`thetaK_eq`, by `vertex_weak`, the symmetry of `Δ_𝐔`,
`⟨D_μλ₁, k_μ⟩ = ⟨λ₁, D^*_μk_μ⟩`, and the nondegeneracy of the pairing). The `1`-form of `(i[K, λ], i[ψ, λ], ½m̃(λ))` is
`½m(λ)` (`fSource_M`, `mVert_decomp`), and `m̃` is linear in `λ` (`mTildeL`).
* `Xv_add`, `Xv_smul`, `Yv_add`, `Yv_smul`, `thetaJ_add`, `thetaJ_smul`, `thetaJL`, `pair_thetaJ`, `pair_thetaK`,
  `thetaK_eq`, `mTilde_add`, `mTilde_smul`, `mTildeL`, `fSource_M`. -/

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open SequenceOperators SequenceSymmetry ConcretePairing

section Theta

variable {N n : ℕ} [NeZero n] (a : ℂ)

lemma Xv_add (U : Config N n) (A A' : Form1 N n) (l l' : Form0 N n) (μ : Fin 4) (x : Site n) :
    Xv a U (A + A') (l + l') μ x = Xv a U A l μ x + Xv a U A' l' μ x := by
  simp only [Xv, Dfw, Pi.add_apply, Ad_add, smul_add, smul_sub]
  abel

lemma Xv_smul (U : Config N n) (c : ℂ) (A : Form1 N n) (l : Form0 N n) (μ : Fin 4) (x : Site n) :
    Xv a U (c • A) (c • l) μ x = c • Xv a U A l μ x := by
  simp only [Xv, Dfw, Pi.smul_apply, Ad_smul]
  module

lemma Yv_add (A A' : Form1 N n) (l l' : Form0 N n) (μ : Fin 4) (x : Site n) :
    Yv a (A + A') (l + l') μ x = Yv a A l μ x + Yv a A' l' μ x := by
  simp only [Yv, Pi.add_apply, smul_add]
  abel

lemma Yv_smul (c : ℂ) (A : Form1 N n) (l : Form0 N n) (μ : Fin 4) (x : Site n) :
    Yv a (c • A) (c • l) μ x = c • Yv a A l μ x := by
  simp only [Yv, Pi.smul_apply]
  module

/-- **`θ(A₂, λ₂)` from the second entry**: `Σ_μ[X_μ, 𝐉_μ] + D^*_𝐔([Y_μ, 𝐉_μ])_μ`. -/
def thetaJ (U : Config N n) (J A : Form1 N n) (l : Form0 N n) : Form0 N n :=
  (fun x => ∑ μ, brk (Xv a U A l μ x) (J μ x)) + Ds1L a U (fun μ x => brk (Yv a A l μ x) (J μ x))

/-- **`θ(A₂, λ₂)` from the parts of the second entry** (`eq:vertex-theta`): `-iΔ_𝐔[ψ, λ₂] + k₀ + D^*_𝐔k`. -/
def thetaK (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p A : Form1 N n) (l : Form0 N n) : Form0 N n :=
  (-I) • Lap a U (fun x => brk (ψ x) (l x)) + k0V a U A l K ψ p + Ds1L a U (kV a U A l K ψ p)

lemma thetaJ_add (U : Config N n) (J A A' : Form1 N n) (l l' : Form0 N n) :
    thetaJ a U J (A + A') (l + l') = thetaJ a U J A l + thetaJ a U J A' l' := by
  have h1 : (fun μ x => brk (Yv a (A + A') (l + l') μ x) (J μ x)) =
      (fun μ x => brk (Yv a A l μ x) (J μ x)) + (fun μ x => brk (Yv a A' l' μ x) (J μ x)) := by
    funext μ x
    simp only [Pi.add_apply, Yv_add, brk_add_left]
  unfold thetaJ
  rw [h1, map_add]
  funext x
  simp only [Pi.add_apply, Xv_add, brk_add_left, Finset.sum_add_distrib]
  abel

lemma thetaJ_smul (U : Config N n) (J A : Form1 N n) (c : ℂ) (l : Form0 N n) :
    thetaJ a U J (c • A) (c • l) = c • thetaJ a U J A l := by
  have h1 : (fun μ x => brk (Yv a (c • A) (c • l) μ x) (J μ x)) =
      c • (fun μ x => brk (Yv a A l μ x) (J μ x)) := by
    funext μ x
    simp only [Pi.smul_apply, Yv_smul, brk_smul_left]
  unfold thetaJ
  rw [h1, map_smul]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Xv_smul, brk_smul_left, ← Finset.smul_sum, smul_add]

/-- `θ` as a linear map of `(A₂, λ₂)`. -/
def thetaJL (U : Config N n) (J : Form1 N n) : (Form1 N n × Form0 N n) →ₗ[ℂ] Form0 N n where
  toFun v := thetaJ a U J v.1 v.2
  map_add' v w := thetaJ_add a U J v.1 w.1 v.2 w.2
  map_smul' c v := thetaJ_smul a U J v.1 c v.2

/-- **`⟨λ₁, θ⟩ = ⟨Ξ(λ₁; A₂, λ₂), 𝐉⟩`** for `thetaJ`. -/
theorem pair_thetaJ (U : Config N n) (J A : Form1 N n) (l l₁ : Form0 N n) :
    pairForm0 a l₁ (thetaJ a U J A l) = pairForm1 a (XiW a U A l₁ l) J := by
  have hDeriv : (∑ μ, pair0 a (Dfw a U μ l₁) (fun x => brk (Yv a A l μ x) (J μ x))) =
      pairForm0 a l₁ (Ds1L a U (fun μ x => brk (Yv a A l μ x) (J μ x))) := by
    rw [← D0L_transpose, pairForm1_apply']
    rfl
  rw [pairForm1_apply, pair_XiW, hDeriv, ← wpair_form0, ← map_add]
  rfl

/-- **`⟨λ₁, θ⟩ = ⟨Ξ(λ₁; A₂, λ₂), 𝐉⟩`** for `thetaK`, `𝐉 = D^*K + Dψ + p` with `K` antisymmetric (`vertex_weak`). -/
theorem pair_thetaK (ha : a ≠ 0) (U : Config N n) (K : Form2 N n) (hK : ∀ μ ν x, K ν μ x = -K μ ν x)
    (ψ : Form0 N n) (p A : Form1 N n) (l l₁ : Form0 N n) :
    pairForm0 a l₁ (thetaK a U K ψ p A l) = pairForm1 a (XiW a U A l₁ l) (Ds2 a U K + D0 a U ψ + p) := by
  rw [pairForm1_apply, vertex_weak a ha U A l₁ l K hK ψ p]
  have hD : (∑ μ, pair0 a (Dfw a U μ l₁) (kV a U A l K ψ p μ)) =
      pairForm0 a l₁ (Ds1L a U (kV a U A l K ψ p)) := by
    rw [← D0L_transpose, pairForm1_apply']
    rfl
  have hL : pair0 a (Lap a U l₁) (fun x => brk (ψ x) (l x)) =
      pairForm0 a l₁ (Lap a U (fun x => brk (ψ x) (l x))) := by
    rw [← wpair_form0]
    exact Lap_symm a U l₁ _
  rw [hD, hL]
  simp only [thetaK, map_add, map_smul, smul_eq_mul]
  rfl

/-- **The two expressions of `θ` agree** at `𝐉 = D^*K + Dψ + p` with `K` antisymmetric. -/
theorem thetaK_eq {r : ℝ} (hr : 0 < r) (U : Config N n) (K : Form2 N n) (hK : ∀ μ ν x, K ν μ x = -K μ ν x)
    (ψ : Form0 N n) (p A : Form1 N n) (l : Form0 N n) :
    thetaK (r : ℂ) U K ψ p A l = thetaJ (r : ℂ) U (Ds2 (r : ℂ) U K + D0 (r : ℂ) U ψ + p) A l := by
  have ha : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply sub_eq_zero.mp
  apply (pairForm0_nondegenerate (N := N) (n := n) hr).2
  intro l₁
  rw [map_sub, pair_thetaK _ ha U K hK, pair_thetaJ, sub_self]

lemma mTilde_add (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p J : Form1 N n) (l l' : Form0 N n) :
    mTilde a U K ψ p J (l + l') = mTilde a U K ψ p J l + mTilde a U K ψ p J l' := by
  funext μ x
  have hb : ∀ ν, Dbw a U ν (l + l') x = Dbw a U ν l x + Dbw a U ν l' x := fun ν => Dbw_add' a U ν l l' x
  have hf : Dfw a U μ (l + l') x = Dfw a U μ l x + Dfw a U μ l' x := Dfw_add'' a U μ l l' x
  have hT : ∀ ν, (if ν ≠ μ then brk (K ν μ x) (Dbw a U ν (l + l') x) +
      a • brk (Dbw a U ν (K ν μ) x) (Dbw a U ν (l + l') x) else 0) =
      (if ν ≠ μ then brk (K ν μ x) (Dbw a U ν l x) + a • brk (Dbw a U ν (K ν μ) x) (Dbw a U ν l x) else 0) +
      (if ν ≠ μ then brk (K ν μ x) (Dbw a U ν l' x) + a • brk (Dbw a U ν (K ν μ) x) (Dbw a U ν l' x) else 0) :=
    fun ν => by
      split_ifs
      · rw [hb, brk_add_right, brk_add_right, smul_add]
        abel
      · simp
  simp only [mTilde, Pi.add_apply]
  rw [Finset.sum_congr rfl fun ν _ => hT ν, Finset.sum_add_distrib, hf]
  simp only [brk_add_right, brk_add_left, smul_add]
  module

lemma mTilde_smul (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p J : Form1 N n) (c : ℂ) (l : Form0 N n) :
    mTilde a U K ψ p J (c • l) = c • mTilde a U K ψ p J l := by
  funext μ x
  have hb : ∀ ν, Dbw a U ν (c • l) x = c • Dbw a U ν l x := fun ν => Dbw_smul' a U ν c l x
  have hf : Dfw a U μ (c • l) x = c • Dfw a U μ l x := Dfw_smul' a U μ c l x
  have hT : ∀ ν, (if ν ≠ μ then brk (K ν μ x) (Dbw a U ν (c • l) x) +
      a • brk (Dbw a U ν (K ν μ) x) (Dbw a U ν (c • l) x) else 0) =
      c • (if ν ≠ μ then brk (K ν μ x) (Dbw a U ν l x) + a • brk (Dbw a U ν (K ν μ) x) (Dbw a U ν l x) else 0) :=
    fun ν => by
      split_ifs
      · rw [hb, brk_smul_right, brk_smul_right]
        module
      · simp
  simp only [mTilde, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun ν _ => hT ν, ← Finset.smul_sum, hf]
  simp only [brk_smul_right, brk_smul_left]
  module

/-- `m̃` as a linear map of `λ`. -/
def mTildeL (U : Config N n) (K : Form2 N n) (ψ : Form0 N n) (p J : Form1 N n) : Form0 N n →ₗ[ℂ] Form1 N n where
  toFun l := mTilde a U K ψ p J l
  map_add' l l' := mTilde_add a U K ψ p J l l'
  map_smul' c l := mTilde_smul a U K ψ p J c l

end Theta

section FSource

variable {N : ℕ} [NeZero N] {S : Lattices.SeqDom}

/-- **The `1`-form of `(i[K, λ], i[ψ, λ], ½m̃(λ))` is `½m(λ)`** (`mVert_decomp`), so that it depends on `(K, ψ, p)`
through `𝐉 = D^*K + Dψ + p` only. -/
theorem fSource_M (U : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (l : Form0 N (SequenceAverages.N0 S)) :
    let J := Ds2 (PairConcrete.aC S) U K + D0 (PairConcrete.aC S) U ψ + p
    fSource U ((fun μ ν x => I • brk (K μ ν x) (l x)), (fun x => I • brk (ψ x) (l x)),
        (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) U K ψ p J l) =
      (1 / 2 : ℂ) • mVert (PairConcrete.aC S) U J l := by
  intro J
  rw [mVert_decomp (PairConcrete.aC S) (PairConcrete.aC_ne S) U K ψ p l]
  have e1 : (fun ν μ y => (2 * I) • brk (K ν μ y) (l y)) =
      (2 : ℂ) • (fun μ ν x => I • brk (K μ ν x) (l x) : Form2 N (SequenceAverages.N0 S)) := by
    funext ν μ y
    simp only [Pi.smul_apply, smul_smul]
  have e2 : (fun y => (2 * I) • brk (ψ y) (l y)) =
      (2 : ℂ) • (fun x => I • brk (ψ x) (l x) : Form0 N (SequenceAverages.N0 S)) := by
    funext y
    simp only [Pi.smul_apply, smul_smul]
  rw [e1, e2, ← Ds2Lin_eq, ← Ds2Lin_eq, map_smul]
  have e3 : D0 (PairConcrete.aC S) U ((2 : ℂ) • (fun x => I • brk (ψ x) (l x) : Form0 N (SequenceAverages.N0 S))) =
      (2 : ℂ) • D0L (PairConcrete.aC S) U (fun x => I • brk (ψ x) (l x)) :=
    map_smul (D0L (PairConcrete.aC S) U) _ _
  rw [e3]
  simp only [fSource, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  change Ds2Lin (PairConcrete.aC S) U _ + D0L (PairConcrete.aC S) U _ + _ = _
  rw [Ds2Lin_eq (PairConcrete.aC S) U K]
  simp only [J]
  module

end FSource

end WalkFamilies
end CoreLean

end
