module

public import CoreLean.WilsonLoop.Core.LocalisationLocality
public import CoreLean.WilsonLoop.Core.LocalisedFamily
public import CoreLean.WilsonLoop.Core.OuterExpansion

/-!
# The terms of the cubes of a step from a local field with parameters

The proof of Balaban Core `lem:remainder-local` ("The action as a sum over the cubes", "The
parameters") writes the action of the moved background as a sum over the cubes `□` of the step of
the functions `f_□(s; A) = Φ_□(𝓗(s; 𝔟(A)))`: a function `Φ_□` of the fine field which reads it on
the cubes of the centre `Y_c(□)` only, at the field with parameters `𝓗` of
`prop:parameter-field`, with the parameters of the centre at `1`.  By the locality
`prop:parameter-field`(iv) of the field, `f_□` is local about `Y_c(□)`, so that
`eq:parameter-localisation` applies to it.

This file does this for any field of the localisation expansion `H` local for a graph `Γ` on the
cubes (`LocalisationField.IsLocal`), any finite family of centres `D_k` and functions `Φ_k` which
read the fine field on the cubes of `D_k` only (`ReadsCubes`), and any map `b` from a space of
fields `A` to the fields `B'` of `H` (in the Core `𝔟(A) = PΛB'(A)`).

## Main definitions

* `ReadsCubes Δ D Φ`: `Φ` reads the fine field at the bonds whose cube lies in `D` only.
* `LocalisationField.cubeTerm H D Φ b k A s = Φ_k(H((D_k).piecewise 1 s, b(A)))`: the term of the
  cube `k`, with the parameters of its centre set to `1`.

## Main statements

* `readsCubes_iff_dependsOn`: `ReadsCubes` is `DependsOn` of the uncurried function.
* `LocalisationField.IsLocal.dependsOnTouching_comp`: `s ↦ Φ(H(s, B'))` reads the parameters of
  the components touching `D` only.
* `LocalisationField.isLocalisedFamily_cubeTerm`: the terms form a family localised about the
  centres (`ParamExp.IsLocalisedFamily`), holomorphic in the parameters and in `A`.
* `LocalisationField.norm_cubeTerm_le`: `|f_k(A; s)| ≤ Λ C_𝐇 |b(A)|` for `Φ_k` Lipschitz at `0`
  with the constant `Λ`.
* `LocalisationField.IsLocal.cubeTerm_congr`: on the unit box of `Y \ D_k`, `f_k(A; s)` reads
  `b(A)` at the bonds of `Y` only (`prop:parameter-field`(iv)).
* `LocalisationField.cubeTerm_one`: `f_k(A; 1) = Φ_k(H(1, b(A)))`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:remainder-local` and its proof,
  `prop:parameter-field`(iii), (iv), `eq:parameter-localisation`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n m : ℕ} {ι : Type*} {E : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Functions of a field which read it on a set of cubes -/

/-- **`Φ` reads the field at the bonds whose cube lies in `D` only** (Balaban Core, the proof of
`lem:remainder-local`: `Φ_□` reads the field on the cells of `Y_c(□)`): two fields which agree at
the positive bonds `(μ, x)` whose cube `Δ μ x` lies in `D` have the same value. -/
def ReadsCubes (Δ : Fin 4 → Site n → ι) (D : Set ι) (Φ : (Fin 4 → Site n → Mat) → E) : Prop :=
  ∀ ⦃A A' : Fin 4 → Site n → Mat⦄, (∀ μ x, Δ μ x ∈ D → A μ x = A' μ x) → Φ A = Φ A'

namespace ReadsCubes

variable {Δ : Fin 4 → Site n → ι} {D D' : Set ι}
  {Φ : (Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ) → E}

/-- A function which reads the field on `D` reads it on every larger set. -/
theorem mono (h : ReadsCubes Δ D Φ) (hD : D ⊆ D') : ReadsCubes Δ D' Φ :=
  fun _ _ hA ↦ h fun μ x hx ↦ hA μ x (hD hx)

/-- A function of a function which reads the field on `D` reads it on `D`. -/
theorem comp_left (h : ReadsCubes Δ D Φ) {F : Type*} (f : E → F) : ReadsCubes Δ D (f ∘ Φ) :=
  fun _ _ hA ↦ congrArg f (h hA)

/-- A constant reads the field nowhere. -/
theorem const (c : E) : ReadsCubes Δ D fun _ : Fin 4 → Site n → Mat ↦ c :=
  fun _ _ _ ↦ rfl

/-- **A function which reads the field on `D` sees its restriction to `D` only**:
`Φ(A|_D) = Φ(A)`, with `A|_D` the field extended by zero from the bonds of `D`
(`cubeIndicator`). -/
theorem apply_cubeIndicator (h : ReadsCubes Δ D Φ) (A : Fin 4 → Site n → Mat) :
    Φ (cubeIndicator Δ D A) = Φ A :=
  h fun _ _ hx ↦ cubeIndicator_of_mem hx

end ReadsCubes

/-- **`ReadsCubes` is `DependsOn`** for the uncurried field: `Φ` reads the field on the cubes of
`D` if and only if `A ↦ Φ(curry A)` depends on the bonds `(μ, x)` with `Δ μ x ∈ D` only. -/
theorem readsCubes_iff_dependsOn {Δ : Fin 4 → Site n → ι} {D : Set ι}
    {Φ : (Fin 4 → Site n → Mat) → E} :
    ReadsCubes Δ D Φ ↔
      DependsOn (fun A : Fin 4 × Site n → Mat ↦ Φ (Function.curry A)) {p | Δ p.1 p.2 ∈ D} :=
  ⟨fun h _ _ hA ↦ h fun μ x hx ↦ hA (μ, x) hx,
    fun h A A' hA ↦ h (x := Function.uncurry A) (y := Function.uncurry A')
      fun p hp ↦ hA p.1 p.2 hp⟩

/-! ### The terms of the cubes -/

variable [NeZero n] [NeZero m] {G : GaugeGroup N} [Fintype ι]

namespace LocalisationField

variable (H : LocalisationField G n m ι) {Γ : SimpleGraph ι} {Δ : Fin 4 → Site n → ι}
  {Δ' : Fin 4 → Site m → ι}

variable {H} in
/-- **A function of the field on `D` reads the parameters of the components touching `D` only**
(Balaban Core `prop:parameter-field`(iv)): for a field local for `Γ` and a function `Φ` which
reads the fine field on the cubes of `D` only, at every field `‖B'‖ < ε` the function
`s ↦ Φ(H(s, B'))` depends on the parameters of the components touching `D` only, the value of the
field at a bond of `D` depending on those of the component of its cube
(`IsLocal.dependsOnTouching`). -/
theorem IsLocal.dependsOnTouching_comp [DecidableEq ι] (hH : H.IsLocal Γ Δ Δ')
    {B' : Fin 4 → Site m → Mat} (hB' : ‖B'‖ < H.fieldRadius) {D : Finset ι}
    {Φ : (Fin 4 → Site n → Mat) → E} (hΦ : ReadsCubes Δ (D : Set ι) Φ) :
    ParamExp.DependsOnTouching Γ D fun s ↦ Φ (H s B') :=
  fun S p hp ↦ hΦ fun μ x hx ↦
    (hH.dependsOnTouching hB' μ x).mono (singleton_subset_iff.2 (mem_coe.1 hx)) S p hp

variable [DecidableEq ι] {K X : Type*}

/-- **The term of the cube `k`** (Balaban Core, the proof of `lem:remainder-local`, "The
parameters": `f_□(s; A) = Φ_□(𝓗_n(s; 𝔟(A))|_□)`): the function `Φ_k` of the fine field at the
field `H(s', b(A))`, where `s'` is `s` with the parameters of the centre `D_k` set to `1`. -/
def cubeTerm (D : K → Finset ι) (Φ : K → (Fin 4 → Site n → Mat) → E)
    (b : X → Fin 4 → Site m → Mat) (k : K) (A : X) (s : ι → ℂ) : E :=
  Φ k (H ((D k).piecewise (1 : ι → ℂ) s) (b A))

variable {D : K → Finset ι} {Φ : K → (Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ) → E}
  {b : X → Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ}

theorem cubeTerm_apply (k : K) (A : X) (s : ι → ℂ) :
    H.cubeTerm D Φ b k A s = Φ k (H ((D k).piecewise (1 : ι → ℂ) s) (b A)) :=
  rfl

/-- **At the parameters `1` the term of a cube is `Φ_k(H(1, b(A)))`** (Balaban Core, the proof of
`lem:remainder-local`: `f_□(1; A) = Φ_□(𝓗_n(1; 𝔟(A)))`). -/
@[simp]
theorem cubeTerm_one (k : K) (A : X) : H.cubeTerm D Φ b k A 1 = Φ k (H 1 (b A)) := by
  rw [cubeTerm_apply, piecewise_same]

/-- The parameters `s` with those of a set `T` set to `1` lie in the polydisc with `s`. -/
theorem piecewise_one_mem_domain (T : Finset ι) {s : ι → ℂ} {B' : Fin 4 → Site m → Mat}
    (hp : (s, B') ∈ H.domain) : (T.piecewise (1 : ι → ℂ) s, B') ∈ H.domain := by
  rw [mem_domain] at hp ⊢
  refine ⟨mem_ball_zero_iff.1 (ParamExp.piecewise_mem_ball
    (ParamExp.one_mem_ball H.one_lt_paramRadius) (mem_ball_zero_iff.2 hp.1)), hp.2⟩

variable {H}

/-- **The terms of the cubes form a family localised about the centres** (Balaban Core, the proof
of `lem:remainder-local`, "The parameters", with `prop:parameter-field`(iii), (iv)): for a field
local for `Γ`, functions `Φ_k` which read the fine field on the cubes of the centre `D_k` only and
are holomorphic on a ball containing the values of the field, and a map `b` holomorphic on a set
`U` of fields `A` with `‖b(A)‖ < ε`, the terms `f_k(A; s)` are local about the centres, holomorphic
in the parameters on the polydisc of every radius `r ≤ R`, and holomorphic in `A` on `U`
(`ParamExp.IsLocalisedFamily`). -/
theorem isLocalisedFamily_cubeTerm [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (hH : H.IsLocal Γ Δ Δ')
    (hΦ : ∀ k, ReadsCubes Δ (D k : Set ι) (Φ k)) {ρ : ℝ}
    (hρ : H.normConst * H.fieldRadius < ρ) (hΦd : ∀ k, DifferentiableOn ℂ (Φ k) (ball 0 ρ))
    {U : Set X} (hb : AnalyticOnNhd ℂ b U) (hbU : ∀ A ∈ U, ‖b A‖ < H.fieldRadius) {r : ℝ}
    (hr : r ≤ H.paramRadius) : ParamExp.IsLocalisedFamily Γ D (H.cubeTerm D Φ b) U r := by
  have hΦa (k : K) : AnalyticOnNhd ℂ (Φ k) (ball 0 ρ) :=
    (hΦd k).analyticOnNhd_of_finiteDimensional isOpen_ball
  have hval {s : ι → ℂ} {B' : Fin 4 → Site m → Mat} (hp : (s, B') ∈ H.domain) :
      H s B' ∈ ball 0 ρ :=
    mem_ball_zero_iff.2 ((H.norm_toFun_le hp).trans_lt hρ)
  refine ⟨fun k A hA ↦ ?_, fun k A hA ↦ ?_, fun k p hp ↦ ?_⟩
  · exact (hH.dependsOnTouching_comp (hbU A hA) (hΦ k)).isLocalAbout_piecewise_one
  · -- holomorphy in the parameters: `Φ_k ∘ H(·, b(A))` is holomorphic on the polydisc `‖s‖ < R`
    have hf : AnalyticOnNhd ℂ (fun s ↦ Φ k (H s (b A))) (ball 0 H.paramRadius) := fun s hs ↦
      have hp : (s, b A) ∈ H.domain := H.mem_domain.2 ⟨mem_ball_zero_iff.1 hs, hbU A hA⟩
      AnalyticAt.fun_comp (f := fun s ↦ H s (b A)) (hΦa k _ (hval hp))
        (H.analyticAt_left (mem_ball_zero_iff.1 hs) (hbU A hA))
    exact (ParamExp.analyticOnNhd_comp_piecewise_ball hf
      (ParamExp.one_mem_ball H.one_lt_paramRadius)).mono (ball_subset_ball hr)
  · -- holomorphy in the field: `Φ_k ∘ H(s', ·) ∘ b` at `s' = (D_k).piecewise 1 p`
    intro A hA
    have hp' : (p, b A) ∈ H.domain :=
      H.mem_domain.2 ⟨(mem_ball_zero_iff.1 hp).trans_le hr, hbU A hA⟩
    have hq := H.piecewise_one_mem_domain (D k) hp'
    have hin : AnalyticAt ℂ (fun A ↦ ((D k).piecewise (1 : ι → ℂ) p, b A)) A :=
      analyticAt_const.prod (hb A hA)
    exact AnalyticAt.fun_comp (f := fun A ↦ H ((D k).piecewise (1 : ι → ℂ) p) (b A))
      (hΦa k _ (hval hq))
      (AnalyticAt.fun_comp (f := fun A ↦ ((D k).piecewise (1 : ι → ℂ) p, b A))
        (H.analyticOnNhd _ hq) hin)

/-- **The bound of the terms of the cubes** (Balaban Core, the proof of `lem:remainder-local`, "The
parameters": "each summand costs at most `Ce^{112κ₁}r_*(a₀/a_n)⁴`"): if `Φ_k` is bounded by `Λ`
times the norm of the field on the ball of radius `ρ` which contains the values of the field, then
`|f_k(A; s)| ≤ Λ C_𝐇 |b(A)|` on the polydisc. -/
theorem norm_cubeTerm_le [SeminormedAddCommGroup E] {ρ : ℝ}
    (hρ : H.normConst * H.fieldRadius < ρ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hΦn : ∀ k A', ‖A'‖ < ρ → ‖Φ k A'‖ ≤ Λ * ‖A'‖) (k : K) {A : X}
    (hA : ‖b A‖ < H.fieldRadius) {s : ι → ℂ} (hs : ‖s‖ < H.paramRadius) :
    ‖H.cubeTerm D Φ b k A s‖ ≤ Λ * (H.normConst * ‖b A‖) := by
  have hq := H.piecewise_one_mem_domain (D k) (H.mem_domain.2 ⟨hs, hA⟩)
  refine (hΦn k _ ((H.norm_toFun_le hq).trans_lt hρ)).trans
    (mul_le_mul_of_nonneg_left ?_ hΛ)
  exact H.norm_le _ _ (H.mem_domain.1 hq).1 hA

/-- **On the unit box of `Y \ D_k` the term of a cube reads the field at the parameters supported
in `Y` only** (Balaban Core `prop:parameter-field`(iv), the end of "The parameters"): for `Y ⊇ D_k`
and parameters `s` of the unit box of `Y \ D_k`, the parameters `s'` of the term vanish outside
`Y`, so two fields `A`, `A'` at which `H(s', b(A)) = H(s', b(A'))` for all such `s'` of the polydisc
have the same term.  In the Core this holds when `A` and `A'` agree on the bonds of `Y`: the field
with parameters supported in `Y` reads `𝔟` well inside `Y` only, where `𝔟(A)` reads `A` in `Y`. -/
theorem cubeTerm_congr {k : K} {Y : Finset ι} (hY : D k ⊆ Y) {s : ι → ℂ}
    (hs : s ∈ ParamExp.unitBox (Y \ D k) 0) {A A' : X}
    (hAA' : ∀ s' : ι → ℂ, ‖s'‖ < H.paramRadius → (∀ i ∉ Y, s' i = 0) → H s' (b A) = H s' (b A')) :
    H.cubeTerm D Φ b k A s = H.cubeTerm D Φ b k A' s := by
  have hsR : ‖s‖ < H.paramRadius :=
    mem_ball_zero_iff.1 (ParamExp.unitBox_zero_subset_ball H.one_lt_paramRadius hs)
  refine congrArg (Φ k) (hAA' _ ?_ fun i hi ↦ ?_)
  · exact mem_ball_zero_iff.1 (ParamExp.piecewise_mem_ball
      (ParamExp.one_mem_ball H.one_lt_paramRadius) (mem_ball_zero_iff.2 hsR))
  · rw [piecewise_eq_of_notMem _ _ _ fun h ↦ hi (hY h)]
    exact hs.2 i fun h ↦ hi (mem_sdiff.1 h).1

/-- **On the unit box of `Y \ D_k` the term of a cube reads `b(A)` on `Y` only** (Balaban Core
`prop:parameter-field`(iv)): for a local field and `Y ⊇ D_k`, the parameters `s'` of the term
vanish outside `Y` on the unit box of `Y \ D_k`, so that the field reads `b(A)` at the bonds whose
cube `Δ'` lies in `Y` only (`IsLocal.toFun_congr_right`). -/
theorem IsLocal.cubeTerm_congr (hH : H.IsLocal Γ Δ Δ') {k : K} {Y : Finset ι} (hY : D k ⊆ Y)
    {s : ι → ℂ} (hs : s ∈ ParamExp.unitBox (Y \ D k) 0) {A A' : X}
    (hA : ‖b A‖ < H.fieldRadius) (hA' : ‖b A'‖ < H.fieldRadius)
    (hbb : ∀ μ x, Δ' μ x ∈ Y → b A μ x = b A' μ x) :
    H.cubeTerm D Φ b k A s = H.cubeTerm D Φ b k A' s :=
  LocalisationField.cubeTerm_congr hY hs fun _ hs' hvan ↦
    hH.toFun_congr_right (H.mem_domain.2 ⟨hs', hA⟩) (H.mem_domain.2 ⟨hs', hA'⟩) hvan hbb

end LocalisationField

end CoreLean.WilsonLoop
