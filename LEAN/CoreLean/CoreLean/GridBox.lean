import CoreLean.GridOps
import CoreLean.VertexWeak

/-! # Agreement on boxes of the local expressions of the vertex terms

Two functions on the sites of two tori agree on the boxes of the radius `R` around `x` and `x'` (`BoxAgree`) when they
take the same values at `x + v` and `x' + v` for `|v_i| ≤ R`. Pointwise operations preserve the agreement, a shift by a
unit vector costs one unit of the radius, and so the covariant differences, the commutators, and the local expressions
`m̃`, `k₀`, `k_μ` of `lem:vertex-walks` built from them agree on the boxes of a smaller radius when their arguments agree
on a larger one. At the radius `0` the agreement is the equality of the values at `x` and `x'`.
* `BoxAgree`, `BoxAgree.pt`, `BoxAgree.mono`, `BoxAgree.map`, `BoxAgree.map₂`, `BoxAgree.pi`, `BoxAgree.add_unit`,
  `BoxAgree.sub_unit`;
* `BoxAgree.dfw`, `BoxAgree.dbw`, `BoxAgree.xv`, `BoxAgree.yv`, `BoxAgree.plaq`, `BoxAgree.kappaT`, `BoxAgree.k0V`,
  `BoxAgree.kV`, `BoxAgree.mTilde`, `BoxAgree.jsrc`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths Complex

variable {N : ℕ}

/-- **Agreement on boxes**: `f'(x' + v) = f(x + v)` for `|v_i| ≤ R`. -/
def BoxAgree {α : Type*} {n n' : ℕ} (f : Site n → α) (f' : Site n' → α) (x : Site n) (x' : Site n') (R : ℕ) :
    Prop :=
  ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → f' (ofs x' v) = f (ofs x v)

namespace BoxAgree

variable {α β γ : Type*} {n n' : ℕ} {x : Site n} {x' : Site n'} {R : ℕ}

/-- The agreement at the radius `0` is the equality of the values at the centres. -/
lemma pt {f : Site n → α} {f' : Site n' → α} (h : BoxAgree f f' x x' R) : f' x' = f x := by
  have := h 0 (fun i => by simp)
  rwa [ofs_zero, ofs_zero] at this

lemma mono {f : Site n → α} {f' : Site n' → α} (h : BoxAgree f f' x x' R) {R' : ℕ} (hR : R' ≤ R) :
    BoxAgree f f' x x' R' :=
  fun v hv => h v fun i => (hv i).trans (by exact_mod_cast hR)

lemma of_eq {f g : Site n → α} {f' g' : Site n' → α} (h : BoxAgree g g' x x' R) (e : f = g) (e' : f' = g') :
    BoxAgree f f' x x' R := by
  subst e e'
  exact h

lemma const (c : α) : BoxAgree (fun _ : Site n => c) (fun _ : Site n' => c) x x' R := fun _ _ => rfl

lemma map {f : Site n → α} {f' : Site n' → α} (F : α → β) (h : BoxAgree f f' x x' R) :
    BoxAgree (fun y => F (f y)) (fun y => F (f' y)) x x' R :=
  fun v hv => congrArg F (h v hv)

lemma map₂ {f : Site n → α} {f' : Site n' → α} {g : Site n → β} {g' : Site n' → β} (F : α → β → γ)
    (h : BoxAgree f f' x x' R) (hg : BoxAgree g g' x x' R) :
    BoxAgree (fun y => F (f y) (g y)) (fun y => F (f' y) (g' y)) x x' R :=
  fun v hv => congrArg₂ F (h v hv) (hg v hv)

lemma pi {ι : Type*} {f : ι → Site n → α} {f' : ι → Site n' → α} (h : ∀ i, BoxAgree (f i) (f' i) x x' R) :
    BoxAgree (fun y i => f i y) (fun y i => f' i y) x x' R :=
  fun v hv => funext fun i => h i v hv

/-- **The shift by `+e_μ`** costs one unit of the radius. -/
lemma add_unit [NeZero n] [NeZero n'] {f : Site n → α} {f' : Site n' → α} (h : BoxAgree f f' x x' (R + 1))
    (μ : Fin 4) : BoxAgree (fun y => f (y + unit n μ)) (fun y => f' (y + unit n' μ)) x x' R := by
  intro v hv
  show f' (ofs x' v + unit n' μ) = f (ofs x v + unit n μ)
  rw [add_unit_eq_ofs, add_unit_eq_ofs, ofs_ofs, ofs_ofs]
  refine h _ fun i => ?_
  rw [Pi.add_apply]
  have h1 := hv i
  have h2 := abs_single_le_one μ i (c := 1) (by norm_num)
  push_cast
  exact (abs_add_le _ _).trans (by omega)

/-- **The shift by `-e_μ`** costs one unit of the radius. -/
lemma sub_unit [NeZero n] [NeZero n'] {f : Site n → α} {f' : Site n' → α} (h : BoxAgree f f' x x' (R + 1))
    (μ : Fin 4) : BoxAgree (fun y => f (y - unit n μ)) (fun y => f' (y - unit n' μ)) x x' R := by
  intro v hv
  show f' (ofs x' v - unit n' μ) = f (ofs x v - unit n μ)
  rw [sub_unit_eq_ofs, sub_unit_eq_ofs, ofs_ofs, ofs_ofs]
  refine h _ fun i => ?_
  rw [Pi.add_apply]
  have h1 := hv i
  have h2 := abs_single_le_one μ i (c := -1) (by norm_num)
  push_cast
  exact (abs_add_le _ _).trans (by omega)

section Ops

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero n] [NeZero n'] (a : ℂ) {M : ℕ} {U : Config N n} {U' : Config N n'}

/-- The backward difference with the inverse of the bond variable written out. -/
lemma Dbw_fun (U : Config N n) (μ : Fin 4) (l : Form0 N n) :
    Dbw a U μ l = fun y => a⁻¹ • (Ad (U μ (y - unit n μ))⁻¹ (l (y - unit n μ)) - l y) := by
  funext y
  simp [Dbw, Config.val]

/-- The forward difference written out. -/
lemma Dfw_fun (U : Config N n) (μ : Fin 4) (l : Form0 N n) :
    Dfw a U μ l = fun y => a⁻¹ • (Ad (U μ y) (l (y + unit n μ)) - l y) := rfl

/-- **The forward difference** reads the configuration and the argument one unit further. -/
lemma dfw (hRM : R + 1 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) {l : Form0 N n} {l' : Form0 N n'}
    (hl : BoxAgree l l' x x' (R + 1)) (μ : Fin 4) : BoxAgree (Dfw a U μ l) (Dfw a U' μ l') x x' R := by
  have h := ((hU μ).mono (by omega)).map₂ (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (p : Mat × Mat) =>
    a⁻¹ • (Ad W p.1 - p.2)) ((hl.add_unit μ).map₂ Prod.mk (hl.mono (by omega)))
  rw [Dfw_fun, Dfw_fun]
  exact h

/-- **The backward difference** reads the configuration and the argument one unit further. -/
lemma dbw (hRM : R + 1 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) {l : Form0 N n} {l' : Form0 N n'}
    (hl : BoxAgree l l' x x' (R + 1)) (μ : Fin 4) : BoxAgree (Dbw a U μ l) (Dbw a U' μ l') x x' R := by
  have h := (((hU μ).mono hRM).sub_unit μ).map₂ (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (p : Mat × Mat) =>
    a⁻¹ • (Ad W⁻¹ p.1 - p.2)) ((hl.sub_unit μ).map₂ Prod.mk (hl.mono (by omega)))
  rw [Dbw_fun, Dbw_fun]
  exact h

/-- **`X_μ = 2iA_μ - iD_μλ`.** -/
lemma xv (hRM : R + 1 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) {A : Form1 N n} {A' : Form1 N n'}
    (hA : ∀ μ, BoxAgree (A μ) (A' μ) x x' R) {l : Form0 N n} {l' : Form0 N n'} (hl : BoxAgree l l' x x' (R + 1))
    (μ : Fin 4) : BoxAgree (Xv a U A l μ) (Xv a U' A' l' μ) x x' R :=
  (hA μ).map₂ (fun p q => (2 * I) • p - I • q) (dfw a hRM hU hl μ)

/-- **`Y_μ = iaA_μ + iλ`.** -/
lemma yv {A : Form1 N n} {A' : Form1 N n'} (hA : ∀ μ, BoxAgree (A μ) (A' μ) x x' R) {l : Form0 N n}
    {l' : Form0 N n'} (hl : BoxAgree l l' x x' R) (μ : Fin 4) : BoxAgree (Yv a A l μ) (Yv a A' l' μ) x x' R :=
  (hA μ).map₂ (fun p q => (I * a) • p + I • q) hl

/-- **The plaquette variable** reads the configuration one unit further. -/
lemma plaq (hRM : R + 1 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) (μ ν : Fin 4) :
    BoxAgree (fun y => CoreLean.plaq U μ ν y) (fun y => CoreLean.plaq U' μ ν y) x x' R := by
  refine BoxAgree.of_eq ?_ (funext fun y => plaq_eq U μ ν y) (funext fun y => plaq_eq U' μ ν y)
  have h1 : ∀ κ, BoxAgree (U κ) (U' κ) x x' (R + 1) := fun κ => (hU κ).mono hRM
  exact (((((hU μ).mono (by omega)).map₂ (· * ·) ((h1 ν).add_unit μ)).map₂ (· * ·)
    (((h1 μ).add_unit ν).map (·⁻¹))).map₂ (· * ·) (((hU ν).mono (by omega)).map (·⁻¹)))

/-- **`κ_{μν}(Z)`** reads the configuration three units and its argument two units further. -/
lemma kappaT (hRM : R + 3 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) {Z : Form0 N n} {Z' : Form0 N n'}
    (hZ : BoxAgree Z Z' x x' (R + 2)) (μ ν : Fin 4) :
    BoxAgree (CoreLean.kappaT a U μ ν Z) (CoreLean.kappaT a U' μ ν Z') x x' R := by
  have h3 : ∀ κ, BoxAgree (U κ) (U' κ) x x' (R + 2 + 1) := fun κ => (hU κ).mono (by omega)
  have hg : BoxAgree (fun w => Ad (U ν w * U μ (w + unit n ν))⁻¹ (Ad (CoreLean.plaq U μ ν w)⁻¹ (Z w) - Z w))
      (fun w => Ad (U' ν w * U' μ (w + unit n' ν))⁻¹ (Ad (CoreLean.plaq U' μ ν w)⁻¹ (Z' w) - Z' w)) x x' (R + 2) :=
    (((hU ν).mono (by omega)).map₂ (· * ·) ((h3 μ).add_unit ν)).map₂ (fun W p => Ad W⁻¹ p)
      ((plaq (R := R + 2) (M := M) (by omega) hU μ ν).map₂ (fun P z => Ad P⁻¹ z - z) hZ)
  exact ((hg.sub_unit ν).sub_unit μ).map (fun X => (a ^ 2)⁻¹ • X)

/-- **`(D_UD_Uλ)_{μν}`** reads the configuration and the argument two units further. -/
lemma d1d0 (hRM : R + 2 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) {l : Form0 N n} {l' : Form0 N n'}
    (hl : BoxAgree l l' x x' (R + 2)) (μ ν : Fin 4) :
    BoxAgree (D1 a U (D0 a U l) μ ν) (D1 a U' (D0 a U' l') μ ν) x x' R := by
  have h := (dfw a (R := R) (by omega) hU (dfw a (R := R + 1) (by omega) hU hl ν) μ).map₂ (fun X Y : Mat => X - Y)
    (dfw a (R := R) (by omega) hU (dfw a (R := R + 1) (by omega) hU hl μ) ν)
  exact h

variable {A : Form1 N n} {A' : Form1 N n'} {l : Form0 N n} {l' : Form0 N n'} {K : Form2 N n} {K' : Form2 N n'}
  {ψ : Form0 N n} {ψ' : Form0 N n'} {p : Form1 N n} {p' : Form1 N n'}

/-- **`k₀`** (`eq:vertex-weak`) reads its arguments three units further. -/
lemma k0V (hRM : R + 3 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) (hA : ∀ μ, BoxAgree (A μ) (A' μ) x x' M)
    (hl : BoxAgree l l' x x' M) (hK : ∀ μ ν, BoxAgree (K μ ν) (K' μ ν) x x' M) (hψ : BoxAgree ψ ψ' x x' M)
    (hp : ∀ μ, BoxAgree (p μ) (p' μ) x x' M) :
    BoxAgree (CoreLean.k0V a U A l K ψ p) (CoreLean.k0V a U' A' l' K' ψ' p') x x' R := by
  have hE := fun μ ν =>
    ((((dfw a (R := R) (by omega) hU ((hA ν).mono (by omega)) μ).map (fun X : Mat => (2 * I) • X)).map₂ brk
      ((hK μ ν).mono (by omega))).map₂ (· + ·)
      (((d1d0 a (R := R) (by omega) hU (hl.mono (by omega)) μ ν).map (fun X : Mat => -I • X)).map₂
        (fun X Y : Mat => (1 / 2 : ℂ) • brk X Y) ((hK μ ν).mono (by omega)))).map₂ (· + ·)
      ((kappaT a (R := R) hRM hU ((((hl.map (fun X : Mat => I • X)).map₂ brk (hK μ ν)).mono (by omega))) μ ν).map
        (fun X : Mat => (1 / 2 : ℂ) • X))
  have hk0K := (BoxAgree.pi fun μ => BoxAgree.pi fun ν => hE μ ν).map
    (fun g : Fin 4 → Fin 4 → Mat => ∑ μ, ∑ ν, if μ ≠ ν then g μ ν else 0)
  have hk0psi := (BoxAgree.pi fun μ => (dbw a (R := R) (by omega) hU (xv a (R := R + 1) (by omega) hU
    (fun ν => (hA ν).mono (by omega)) (hl.mono (by omega)) μ) μ).map₂ brk (hψ.mono (by omega))).map
      (fun g : Fin 4 → Mat => ∑ μ, g μ)
  have hXp := (BoxAgree.pi fun μ => (xv a (R := R) (by omega) hU (fun ν => (hA ν).mono (by omega))
    (hl.mono (by omega)) μ).map₂ brk ((hp μ).mono (by omega))).map (fun g : Fin 4 → Mat => ∑ μ, g μ)
  exact (hk0K.map₂ (· + ·) hk0psi).map₂ (· + ·) hXp

/-- **`k_κ`** (`eq:vertex-weak`) reads its arguments three units further. -/
lemma kV (hRM : R + 3 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M) (hA : ∀ μ, BoxAgree (A μ) (A' μ) x x' M)
    (hl : BoxAgree l l' x x' M) (hK : ∀ μ ν, BoxAgree (K μ ν) (K' μ ν) x x' M) (hψ : BoxAgree ψ ψ' x x' M)
    (hp : ∀ μ, BoxAgree (p μ) (p' μ) x x' M) (κ : Fin 4) :
    BoxAgree (CoreLean.kV a U A l K ψ p κ) (CoreLean.kV a U' A' l' K' ψ' p' κ) x x' R := by
  have hA' : ∀ R', R' ≤ M → ∀ μ, BoxAgree (A μ) (A' μ) x x' R' := fun R' h μ => (hA μ).mono h
  have hK' : ∀ R', R' ≤ M → ∀ μ ν, BoxAgree (K μ ν) (K' μ ν) x x' R' := fun R' h μ ν => (hK μ ν).mono h
  -- `k_{K,1}`
  have hK1 := (BoxAgree.pi fun ν =>
    ((xv a (R := R) (by omega) hU (hA' R (by omega)) (hl.mono (by omega)) ν).map₂ brk (hK' R (by omega) κ ν)).map₂
      (· + ·) (((dfw a (R := R) (by omega) hU (xv a (R := R + 1) (by omega) hU (hA' (R + 1) (by omega))
        (hl.mono (by omega)) ν) κ).map (fun X : Mat => a • X)).map₂ brk (hK' R (by omega) κ ν))).map
    (fun g : Fin 4 → Mat => ∑ ν, if κ ≠ ν then g ν else 0)
  -- `k_{K,2}`
  have hDY : ∀ μ, BoxAgree (Dfw a U μ (Yv a A l κ)) (Dfw a U' μ (Yv a A' l' κ)) x x' (R + 1) := fun μ =>
    dfw a (R := R + 1) (by omega) hU (yv a (hA' (R + 2) (by omega)) (hl.mono (by omega)) κ) μ
  have t1 := fun μ => ((hDY μ).mono (R' := R) (by omega)).map₂ brk (hK' R (by omega) μ κ)
  have t2 := fun μ => ((((hU μ).mono (R' := R + 1) (by omega)).map₂
    (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Mat) => Ad W⁻¹ X)
      (((hA' (R + 1) (by omega) κ).map (fun X : Mat => I • X)).map₂ brk (hK' (R + 1) (by omega) μ κ))).sub_unit μ).map₂
    (fun X Y : Mat => X - Y) (((hA' R (by omega) κ).map (fun X : Mat => I • X)).map₂ brk (hK' R (by omega) μ κ))
  have t3 := fun μ => ((((hU μ).mono (R' := R + 1) (by omega)).map₂
    (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Mat) => Ad W⁻¹ X)
      ((hDY μ).map₂ brk (hK' (R + 1) (by omega) μ κ))).sub_unit μ).map₂ (fun X Y : Mat => X - Y) (t1 μ)
  have hK2 := (BoxAgree.pi fun μ => ((t1 μ).map₂ (· + ·) (t2 μ)).map₂ (· + ·) (t3 μ)).map
    (fun g : Fin 4 → Mat => ∑ μ, if μ ≠ κ then g μ else 0)
  -- `k_ψ`
  have hX1 := (xv a (R := R + 1) (by omega) hU (hA' (R + 1) (by omega)) (hl.mono (by omega)) κ).map₂ brk
    (hψ.mono (by omega))
  have hX2 := ((dbw a (R := R + 1) (by omega) hU (xv a (R := R + 2) (by omega) hU (hA' (R + 2) (by omega))
    (hl.mono (by omega)) κ) κ).map (fun X : Mat => a • X)).map₂ brk (hψ.mono (by omega))
  have hX3 := ((hA' (R + 1) (by omega) κ).map (fun X : Mat => I • X)).map₂ brk (hψ.mono (by omega))
  have hDbY := dbw a (R := R + 1) (by omega) hU (yv a (hA' (R + 2) (by omega)) (hl.mono (by omega)) κ) κ
  have hX4 := hDbY.map₂ brk (hψ.mono (by omega))
  have hUR : BoxAgree (U κ) (U' κ) x x' R := (hU κ).mono (by omega)
  have hpsi := ((((hUR.map₂ (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Mat) => -Ad W X) (hX1.add_unit κ)).map₂
    (· + ·) (hUR.map₂ (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Mat) => -Ad W X) (hX2.add_unit κ))).map₂ (· + ·)
      ((hUR.map₂ (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Mat) => Ad W X) (hX3.add_unit κ)).map₂
        (fun X Y : Mat => X - Y) (((hA' R (by omega) κ).map (fun X : Mat => I • X)).map₂ brk
          (hψ.mono (by omega))))).map₂ (· + ·) ((hDbY.mono (by omega)).map₂ brk (hψ.mono (by omega)))).map₂ (· + ·)
    ((hUR.map₂ (fun (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Mat) => Ad W X) (hX4.add_unit κ)).map₂
      (fun X Y : Mat => X - Y) ((hDbY.mono (by omega)).map₂ brk (hψ.mono (by omega))))
  have hYp := (yv a (hA' R (by omega)) (hl.mono (by omega)) κ).map₂ brk ((hp κ).mono (by omega))
  exact ((hK1.map₂ (· + ·) hK2).map₂ (· + ·) hpsi).map₂ (· + ·) hYp

/-- **`m̃_μ`** (`lem:vertex-walks`) reads `𝐔`, `K`, `ψ`, `λ` one unit further and `p`, `𝐉` at the same radius. -/
lemma mTilde (hRM : R + 1 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M)
    (hK : ∀ μ ν, BoxAgree (K μ ν) (K' μ ν) x x' (R + 1)) (hψ : BoxAgree ψ ψ' x x' (R + 1))
    (hp : ∀ μ, BoxAgree (p μ) (p' μ) x x' R) {J : Form1 N n} {J' : Form1 N n'}
    (hJ : ∀ μ, BoxAgree (J μ) (J' μ) x x' R) (hl : BoxAgree l l' x x' (R + 1)) (μ : Fin 4) :
    BoxAgree (CoreLean.mTilde a U K ψ p J l μ) (CoreLean.mTilde a U' K' ψ' p' J' l' μ) x x' R := by
  have hDl := dfw a hRM hU hl μ
  have hS := (BoxAgree.pi fun ν =>
    (((hK ν μ).mono (by omega)).map₂ brk (dbw a hRM hU hl ν)).map₂ (· + ·)
      (((dbw a hRM hU (hK ν μ) ν).map₂ brk (dbw a hRM hU hl ν)).map (fun X : Mat => a • X))).map
    (fun g : Fin 4 → Mat => ∑ ν, if ν ≠ μ then g ν else 0)
  have hP := (((hψ.mono (by omega)).map₂ brk hDl).map₂ (· + ·)
    (((dfw a hRM hU hψ μ).map₂ brk hDl).map (fun X : Mat => a • X)))
  exact ((((hp μ).map₂ (fun X Y : Mat => (2 * I) • brk X Y) (hl.mono (by omega))).map₂
    (fun X Y : Mat => X - (2 * I) • Y) hS).map₂ (fun X Y : Mat => X - (2 * I) • Y) hP).map₂
      (fun X Y : Mat => X - (I * a) • Y) (hDl.map₂ brk (hJ μ))

/-- **`𝐉 = D^*K + Dψ + p`** reads `𝐔`, `K`, `ψ` one unit further and `p` at the same radius. -/
lemma jsrc (hRM : R + 1 ≤ M) (hU : ∀ μ, BoxAgree (U μ) (U' μ) x x' M)
    (hK : ∀ μ ν, BoxAgree (K μ ν) (K' μ ν) x x' (R + 1)) (hψ : BoxAgree ψ ψ' x x' (R + 1))
    (hp : ∀ μ, BoxAgree (p μ) (p' μ) x x' R) (μ : Fin 4) :
    BoxAgree ((Ds2 a U K + D0 a U ψ + p) μ) ((Ds2 a U' K' + D0 a U' ψ' + p') μ) x x' R := by
  have h := (((BoxAgree.pi fun ν => dbw a hRM hU (hK ν μ) ν).map
    (fun g : Fin 4 → Mat => ∑ ν, if ν ≠ μ then g ν else 0)).map₂ (· + ·) (dfw a hRM hU hψ μ)).map₂ (· + ·) (hp μ)
  exact h

end Ops

end BoxAgree

end GridMaps
end CoreLean
