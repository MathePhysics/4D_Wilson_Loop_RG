module

public import CoreLean.WilsonLoop.Core.SignedPermRelativeAverage
public import CoreLean.RelativeAverageLinear
public import CoreLean.MultiscaleAverages
public import CoreLean.GridSupTFam

@[expose] public section

/-! # The averages `Q` of `1`-forms across lattices

`relLog_agree`: the relative average of configurations and `1`-forms which agree on boxes agrees, hence (by
`fderiv_eq_comp`, which needs no differentiability) its linear part `Q(𝐔)` does (`Qlin_agree`), and by induction on the
levels the composite averages `Q_j(𝐔)` do (`Qcomp_agree`). `Qlin_agreeP`, `Qcomp_agreeP`: the same for configurations and
`1`-forms which agree along a permutation `σ` of the directions, for `σ = 1` or if the transports from the ends of the bonds do
not depend on the first path. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Rel

open AverageHolo BlockPaths RelativeAverage AxialStraightLattice

/-- **The averages `M(𝐔)` with the series `Log` of configurations agreeing on boxes agree.** -/
lemma avgLogU_agree {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ x, Fintype (P x)] {n n' : ℕ} [NeZero n]
    [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R)
    (κ : Fin 4) (L : ℕ) (off : ι → Fin 4 → ℤ) (ord : ∀ x, P x → List (Fin 4))
    (hL : |(L : ℤ)| + 1 ≤ R) (h1 : ∀ x Γ, ((ord x Γ).map fun μ => |off x μ|).sum + |(L : ℤ)| + 1 ≤ R)
    (h2 : ∀ x i, |off x i| + |(L : ℤ)| + 1 ≤ R) :
    avgLogU V' y' κ L off ord = avgLogU V y κ L off ord := by
  have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| = 0 := fun i => by simp
  have e1 : (fun x Γ => V'.hol (stair y' (off x) (ord x Γ) 0)) =
      (fun x Γ => V.hol (stair y (off x) (ord x Γ) 0)) := by
    funext x Γ
    exact hol_stair_agree h (off x) (ord x Γ) 0 (fun i => by
      have := h1 x Γ; have := h0 i; have := abs_nonneg (L : ℤ); omega)
  have e2 : (fun x => V'.hol (segZ κ (ofs y' (off x)) (L : ℤ))) =
      (fun x => V.hol (segZ κ (ofs y (off x)) (L : ℤ))) := by
    funext x
    exact hol_segZ_agree h κ (off x) L (h2 x)
  have hsh : AgreeOn V V' (ofs y (Pi.single κ (L : ℤ))) (ofs y' (Pi.single κ (L : ℤ))) (R - L) := by
    refine h.shift _ _ fun i => ?_
    have hc : |(Pi.single κ (L : ℤ) : Fin 4 → ℤ) i| ≤ |(L : ℤ)| := by
      by_cases hi : i = κ
      · subst hi; simp
      · simp [hi]
    have hn : |(L : ℤ)| = L := abs_of_nonneg (by positivity)
    have hle : L ≤ R := by omega
    push_cast [hle]
    omega
  have e3 : (fun x Γ' => V'.hol (stair (ofs y' (Pi.single κ (L : ℤ))) (off x) (ord x Γ') 0)) =
      (fun x Γ' => V.hol (stair (ofs y (Pi.single κ (L : ℤ))) (off x) (ord x Γ') 0)) := by
    funext x Γ
    refine hol_stair_agree hsh (off x) (ord x Γ) 0 (fun i => ?_)
    have := h1 x Γ
    have := h0 i
    have hn : |(L : ℤ)| = L := abs_of_nonneg (by positivity)
    have hle : L ≤ R := by omega
    push_cast [hle]
    omega
  have e4 : V'.hol (segZ κ y' L) = V.hol (segZ κ y L) := by
    have := hol_segZ_agree h κ 0 L (fun i => by have := h0 i; omega)
    rwa [ofs_zero, ofs_zero] at this
  have hl : ∀ x Γ Γ', V'.hol (lpath y' κ L off ord x Γ Γ') = V.hol (lpath y κ L off ord x Γ Γ') :=
    fun x Γ Γ' => by
      rw [← loop_eq_hol, ← loop_eq_hol]
      simp only [Average.loop]
      rw [congrFun (congrFun e1 x) Γ, congrFun e2 x, congrFun (congrFun e3 x) Γ', e4]
  unfold avgLogU betaLog
  simp only [hl, e4]

/-- **`M(𝐔)(c)` of configurations agreeing on the boxes of the radius `7h + 2`.** -/
lemma avgM_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) (κ : Fin 4) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) :
    avgM V' y' κ hh = avgM V y κ hh := by
  unfold avgM
  have habs : |((2 * hh + 1 : ℕ) : ℤ)| = 2 * (hh : ℤ) + 1 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; push_cast; ring
  refine avgLogU_agree h κ (2 * hh + 1) (offP hh) (ordG hh) (by rw [habs]; omega)
    (fun x Γ => ?_) (fun x i => by have := abs_offP_le hh x i; rw [habs]; omega)
  have hlen : (ordG hh x Γ).length = 4 := (ordG_perm hh x Γ).length_eq
  have hs : ((ordG hh x Γ).map fun μ => |offP hh x μ|).sum ≤
      ((ordG hh x Γ).map fun μ => |offP hh x μ|).length • (hh : ℤ) := by
    refine List.sum_le_length_nsmul _ _ fun a ha => ?_
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 ha
    exact abs_offP_le hh x μ
  rw [List.length_map, hlen] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs
  rw [habs]
  omega

/-- The moved configurations `e^{iB}𝐔` of agreeing configurations and `1`-forms agree. -/
lemma moveC_agree {n n' : ℕ} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) {B : Fin 4 → Site n → Mat} {B' : Fin 4 → Site n' → Mat}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) :
    AgreeOn (moveC V B) (moveC V' B') y y' R := fun v hv μ => by
  unfold moveC
  rw [hB v hv μ, h v hv μ]

/-- The site factors of agreeing configurations and `1`-forms agree. -/
lemma siteFactor_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) {B : Fin 4 → Site n → Mat} {B' : Fin 4 → Site n' → Mat}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (hh : ℕ)
    (hR : 4 * hh + 1 ≤ R) : siteFactor V' B' y' hh = siteFactor V B y hh := by
  have hm := moveC_agree h hB
  have e : ∀ x, RelativeAverage.trans (moveC V' B') y' hh x = RelativeAverage.trans (moveC V B) y hh x :=
    fun x => GridMaps.trans_agree hm hh hR x
  have e' : ∀ x, RelativeAverage.trans V' y' hh x = RelativeAverage.trans V y hh x :=
    fun x => GridMaps.trans_agree h hh hR x
  unfold siteFactor
  simp only [e, e']

/-- **The relative averages of agreeing configurations and `1`-forms agree** (radius `7h + 2`). -/
lemma relLog_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) {B : Fin 4 → Site n → Mat} {B' : Fin 4 → Site n' → Mat}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (κ : Fin 4) (hh : ℕ)
    (hR : 7 * hh + 2 ≤ R) : relLog V' B' y' κ hh = relLog V B y κ hh := by
  have hm := moveC_agree h hB
  have hsh : ∀ i, |(Pi.single κ ((2 * hh + 1 : ℕ) : ℤ) : Fin 4 → ℤ) i| + ((R - (2 * hh + 1) : ℕ) : ℤ) ≤ R :=
      fun i => by
    have hc : |(Pi.single κ ((2 * hh + 1 : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((2 * hh + 1 : ℕ) : ℤ) := by
      by_cases hi : i = κ
      · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
      · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
    have hle : 2 * hh + 1 ≤ R := by omega
    push_cast [hle] at hc ⊢
    omega
  have hA' := h.shift _ _ hsh
  have hB' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R - (2 * hh + 1) : ℕ) : ℤ)) → ∀ μ,
      B' μ (ofs (ofs y' (Pi.single κ ((2 * hh + 1 : ℕ) : ℤ))) v) =
        B μ (ofs (ofs y (Pi.single κ ((2 * hh + 1 : ℕ) : ℤ))) v) := fun v hv μ => by
    rw [ofs_ofs, ofs_ofs]
    refine hB _ (fun i => ?_) μ
    rw [Pi.add_apply]
    have := hsh i
    have := hv i
    exact (abs_add_le _ _).trans (by omega)
  unfold relLog relAvg cPlus
  rw [siteFactor_agree h hB hh (by omega), siteFactor_agree hA' hB' hh (by omega), avgM_agree hm κ hh (by omega),
    avgM_agree h κ hh (by omega)]

end Rel

/-- **The derivative at `0` of a function of a local part.** When `g = f ∘ ρ` and `f = g ∘ σ` for continuous linear
maps `ρ`, `σ`, then `g' (0) = f'(0) ∘ ρ`: by the chain rule if `f` is differentiable at `0`, and otherwise neither is
and both derivatives vanish. -/
lemma fderiv_eq_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] (f : E → G) (g : F → G) (ρ : F →L[ℂ] E)
    (σ : E →L[ℂ] F) (hg : ∀ x, g x = f (ρ x)) (hf : ∀ x, f x = g (σ x)) :
    fderiv ℂ g 0 = (fderiv ℂ f 0).comp ρ := by
  have eg : g = f ∘ ρ := funext hg
  have ef : f = g ∘ σ := funext hf
  by_cases hd : DifferentiableAt ℂ f 0
  · rw [eg, fderiv_comp (0 : F) (by rw [map_zero]; exact hd) ρ.differentiableAt, ρ.fderiv, map_zero]
  · have hd' : ¬ DifferentiableAt ℂ g 0 := fun hd' => hd (by
      rw [ef]
      exact (by rw [map_zero]; exact hd' : DifferentiableAt ℂ g (σ 0)).comp 0 σ.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
    rfl

section Lin

open RelativeAverage

open Classical in
/-- **The local pull-back of `1`-forms** from the box of the radius `R` around `y'` to that around `y`, `0` elsewhere. -/
def locPull {n n' : ℕ} [NeZero n] (y : Site n) (y' : Site n') (R : ℕ) :
    (Fin 4 → Site n' → Mat) →ₗ[ℂ] (Fin 4 → Site n → Mat) where
  toFun B' ν z := if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then B' ν (ofs y' fun i => (z i - y i).valMinAbs) else 0
  map_add' B B' := by
    funext ν z
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c B := by
    funext ν z
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma locPull_ofs {n n' : ℕ} [NeZero n] (y : Site n) (y' : Site n') (R : ℕ) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (B' : Fin 4 → Site n' → Mat) (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ (R : ℤ)) (ν : Fin 4) :
    locPull y y' R B' ν (ofs y v) = B' ν (ofs y' v) := by
  classical
  have hv' : ∀ j, 2 * |v j| < (n : ℤ) := fun j => by have := hv j; omega
  show (if ∀ i, |(ofs y v i - y i).valMinAbs| ≤ (R : ℤ) then B' ν (ofs y' fun i => (ofs y v i - y i).valMinAbs)
    else 0) = _
  simp only [vma_ofs_sub y v hv', hv, implies_true, ↓reduceIte]

/-- **The linear parts `Q(𝐔)` of the relative averages of agreeing configurations agree on agreeing `1`-forms.** -/
lemma Qlin_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {B : Fin 4 → Site n → Mat} {B' : Fin 4 → Site n' → Mat}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' μ (ofs y' v) = B μ (ofs y v)) (κ : Fin 4) :
    Qlin V' y' κ hh B' = Qlin V y κ hh B := by
  have hpull : ∀ B'' : Fin 4 → Site n' → Mat,
      relLog V' B'' y' κ hh = relLog V (locPull y y' R B'') y κ hh := fun B'' =>
    relLog_agree h (fun v hv μ => (locPull_ofs y y' R hRn B'' v hv μ).symm) κ hh hR
  have hpush : ∀ B'' : Fin 4 → Site n → Mat,
      relLog V B'' y κ hh = relLog V' (locPull y' y R B'') y' κ hh := fun B'' =>
    (relLog_agree h (fun v hv μ => locPull_ofs y' y R hRn' B'' v hv μ) κ hh hR).symm
  have hself : ∀ B'' : Fin 4 → Site n → Mat,
      relLog V B'' y κ hh = relLog V (locPull y y R B'') y κ hh := fun B'' =>
    (relLog_agree (V' := V) (y' := y) (fun _ _ _ => rfl) (fun v hv μ => locPull_ofs y y R hRn B'' v hv μ) κ hh
      hR).symm
  have d1 := fderiv_eq_comp (fun B => relLog V B y κ hh) (fun B' => relLog V' B' y' κ hh)
    (LinearMap.toContinuousLinearMap (locPull y y' R)) (LinearMap.toContinuousLinearMap (locPull y' y R)) hpull hpush
  have d2 := fderiv_eq_comp (fun B => relLog V B y κ hh) (fun B => relLog V B y κ hh)
    (LinearMap.toContinuousLinearMap (locPull y y R)) (ContinuousLinearMap.id ℂ _) hself fun _ => rfl
  -- the pulled-back form and `B` agree on the box
  have hpp : locPull y y R (locPull y y' R B') = locPull y y R B := by
    classical
    funext ν z
    show (if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then locPull y y' R B' ν (ofs y fun i => (z i - y i).valMinAbs)
      else 0) = (if ∀ i, |(z i - y i).valMinAbs| ≤ (R : ℤ) then B ν (ofs y fun i => (z i - y i).valMinAbs) else 0)
    split_ifs with hz
    · rw [locPull_ofs y y' R hRn B' _ hz ν]
      exact hB _ hz ν
    · rfl
  have key : fderiv ℂ (fun B' => relLog V' B' y' κ hh) 0 B' = fderiv ℂ (fun B => relLog V B y κ hh) 0 B := by
    rw [d1, ContinuousLinearMap.comp_apply, d2]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [hpp]
  unfold Qlin
  rw [smul_apply, smul_apply, key]

/-- **The linear parts `Q(𝐔)` of the relative averages along `σ`**: configurations and `1`-forms which agree along `σ` have the
same `Q` at corresponding bonds, for `σ = 1` or if the transports from the two ends of the bond do not depend on the first
path. -/
lemma Qlin_agreeP {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n}
    {y' : Site n'} {R : ℕ} (h : AgreeP σ V V' y y' R) (hh : ℕ) (hR : 7 * hh + 2 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) {B : Fin 4 → Site n → Mat} {B' : Fin 4 → Site n' → Mat}
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ μ, B' (σ μ) (ofs y' (v ∘ σ.symm)) = B μ (ofs y v)) (κ : Fin 4)
    (hg : σ = 1 ∨ GoodAt V y hh ∧ GoodAt V (cPlus y κ hh) hh) :
    Qlin V' y' (σ κ) hh B' = Qlin V y κ hh B := by
  rcases hg with rfl | ⟨hg₀, hg₁⟩
  · exact Qlin_agree h hh hR hRn hRn' hB κ
  -- the permuted configuration and `1`-form agree with `V'` and `B'` on the box
  have hBiso : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ∀ μ,
      B' μ (ofs y' w) = RetainedUnit.isoForm (dirP σ) 0 V B μ (ofs ((dirP σ).apply y) w) := by
    intro w hw ν
    obtain ⟨μ, rfl⟩ := σ.surjective ν
    have hv : w = (w ∘ σ) ∘ σ.symm := by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have e : (dirP σ).inv (ofs ((dirP σ).apply y) w - 0) = ofs y (w ∘ σ) := by
      rw [sub_zero, dirP_inv, dirP_apply]
      funext i
      simp [ofs]
    have e1 : RetainedUnit.isoForm (dirP σ) 0 V B (σ μ) (ofs ((dirP σ).apply y) w) =
        B (σ.symm (σ μ)) ((dirP σ).inv (ofs ((dirP σ).apply y) w - 0)) := rfl
    rw [e1, e, Equiv.symm_apply_apply, ← hB (w ∘ σ) (fun i => hw _) μ, ← hv]
  refine (Qlin_agree h.toOn hh hR hRn hRn' hBiso (σ κ)).trans ?_
  -- the relative average of the permuted data near `B = 0`
  have hev : (fun B' => relLog ((dirP σ).config 0 V) B' ((dirP σ).apply y) (σ κ) hh) ∘ (dirP σ).isoFormCLE 0 V =ᶠ[nhds 0]
      fun B => relLog V B y κ hh := by
    filter_upwards [(dirP σ).relLog_config_of_goodAt 0 y V κ hh rfl hg₀ hg₁] with B hB
    rw [add_zero] at hB
    exact hB
  have h1 := ((dirP σ).isoFormCLE 0 V).comp_right_fderiv (𝕜 := ℂ)
    (f := fun B' => relLog ((dirP σ).config 0 V) B' ((dirP σ).apply y) (σ κ) hh) (x := 0)
  rw [map_zero] at h1
  have e := congrArg (fun F : Form1 N n →L[ℂ] Mat => F B) (h1.symm.trans hev.fderiv_eq)
  unfold Qlin
  rw [smul_apply, smul_apply]
  exact congrArg _ e

end Lin

section Comp

open MultiscaleAverages LevelsBridge RelativeAverage AxialStraightLattice

variable (hh : ℕ) {m k m' k' : ℕ}

/-- **The composite averages `Q_l(𝐔)` of configurations and `1`-forms agreeing on fine boxes agree on the boxes of
the levels** (the radii of `Mpow_agree`). -/
lemma Qcomp_agree (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (nn hh m k 0))
    (U' : Config N (nn hh m' k' 0)) (A : Form1 N (nn hh m k 0)) (A' : Form1 N (nn hh m' k' 0))
    (K₀ : ℕ) (hsm : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh m k j : ℤ))
    (hsm' : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh m' k' j : ℤ)) :
    ∀ (l : ℕ), l ≤ k → l ≤ k' → l ≤ K₀ → ∀ (y : Site (nn hh m k l)) (y' : Site (nn hh m' k' l)) (R : ℕ),
      AgreeOn U U' (upN hh m k l y) (upN hh m' k' l y') (radL hh l R) →
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
        A' μ (ofs (upN hh m' k' l y') v) = A μ (ofs (upN hh m k l y) v)) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ κ,
        Qcomp hh m' k' inN log U' l A' κ (ofs y' v) = Qcomp hh m k inN log U l A κ (ofs y v)
  | 0, _, _, _, y, y', R, _, hA, v, hv, κ => hA v hv κ
  | l + 1, hl, hl', hlK, y, y', R, hU, hA, v, hv, κ => by
    set R₂ := (2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1 with hR₂
    have hQ := Qcomp_agree inN log U U' A A' K₀ hsm hsm' l (by omega) (by omega) (by omega) (up hh m k l y)
      (up hh m' k' l y') R₂ hU hA
    have hM := Mpow_agree hh inN log U U' l (by omega) (by omega) (up hh m k l y) (up hh m' k' l y') R₂ hU
    rw [Qcomp_succ, Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply, Qstep_apply, Qstep_apply,
      up_ofs hh m' k' l (by omega), up_ofs hh m k l (by omega)]
    have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
    have hw : ∀ i, |Lz hh * v i| + ((7 * hh + 2 : ℕ) : ℤ) ≤ (R₂ : ℤ) := fun i => by
      have := hv i
      have : Lz hh * |v i| ≤ Lz hh * (R : ℤ) := mul_le_mul_of_nonneg_left this hL
      rw [abs_mul, abs_of_nonneg hL]
      unfold Lz at this ⊢
      rw [hR₂]
      push_cast
      nlinarith
    refine Qlin_agree (hM.shift _ _ hw) hh le_rfl (hsm l (by omega)) (hsm' l (by omega)) (fun w hw' μ => ?_) κ
    rw [ofs_ofs, ofs_ofs]
    refine hQ _ (fun i => ?_) μ
    have h1 := hw i
    have h2 := hw' i
    show |Lz hh * v i + w i| ≤ _
    exact (abs_add_le _ _).trans (by omega)

/-- `L^l R ≤ radL_l R`: the fine box of the radius `radL_l R` contains the points of the level `l` within `R`. -/
lemma pow_mul_le_radL : ∀ (l R : ℕ), (2 * hh + 1) ^ l * R ≤ radL hh l R
  | 0, R => by simp [radL]
  | l + 1, R => by
    refine le_trans ?_ (pow_mul_le_radL l ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1))
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

/-- **The composite averages `Q_l(𝐔)` along `σ`**: `Qcomp_agree` for configurations and `1`-forms which agree along `σ` on fine
boxes, for `σ = 1` or if the transports of the averages of the levels below `l` from the sites of the fine box do not depend on
the first path. -/
lemma Qcomp_agreeP {σ : Equiv.Perm (Fin 4)} (U : Config N (nn hh m k 0))
    (U' : Config N (nn hh m' k' 0)) (A : Form1 N (nn hh m k 0)) (A' : Form1 N (nn hh m' k' 0))
    (K₀ : ℕ) (hsm : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh m k j : ℤ))
    (hsm' : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh m' k' j : ℤ)) :
    ∀ (l : ℕ), l ≤ k → l ≤ k' → l ≤ K₀ → ∀ (y : Site (nn hh m k l)) (y' : Site (nn hh m' k' l)) (R : ℕ),
      AgreeP σ U U' (upN hh m k l y) (upN hh m' k' l y') (radL hh l R) →
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
        A' (σ μ) (ofs (upN hh m' k' l y') (v ∘ σ.symm)) = A μ (ofs (upN hh m k l y) v)) →
      (σ = 1 ∨ ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → LevGood hh m k U (ofs (upN hh m k l y) v) l) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ κ,
        Qcomp hh m' k' (fun _ => True) (fun W => LogM (W : Mat)) U' l A' (σ κ) (ofs y' (v ∘ σ.symm)) =
          Qcomp hh m k (fun _ => True) (fun W => LogM (W : Mat)) U l A κ (ofs y v)
  | 0, _, _, _, y, y', R, _, hA, _, v, hv, κ => hA v hv κ
  | l + 1, hl, hl', hlK, y, y', R, hU, hA, hg, v, hv, κ => by
    set R₂ := (2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1 with hR₂
    have hQ := Qcomp_agreeP U U' A A' K₀ hsm hsm' l (by omega) (by omega) (by omega) (up hh m k l y)
      (up hh m' k' l y') R₂ hU hA (hg.imp id fun hg v hv => (hg v hv).mono (Nat.le_succ l))
    have hM := Mpow_agreeP hh (fun _ => True) (fun W => LogM (W : Mat)) U U' l (by omega) (by omega) (up hh m k l y)
      (up hh m' k' l y') R₂ hU
    rw [Qcomp_succ, Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply, Qstep_apply, Qstep_apply,
      up_ofs hh m' k' l (by omega), up_ofs hh m k l (by omega)]
    have hL : (0 : ℤ) ≤ Lz hh := by unfold Lz; omega
    have hw : ∀ i, |Lz hh * v i| + ((7 * hh + 2 : ℕ) : ℤ) ≤ (R₂ : ℤ) := fun i => by
      have := hv i
      have h2 : Lz hh * |v i| ≤ Lz hh * (R : ℤ) := mul_le_mul_of_nonneg_left this hL
      have h3 : (R₂ : ℤ) = Lz hh * (R : ℤ) + (7 * hh + 2 : ℕ) := by rw [hR₂]; unfold Lz; push_cast; ring
      rw [abs_mul, abs_of_nonneg hL, h3]
      exact add_le_add_left h2 _
    -- the transports from the points of the level `l` in the box
    have hgw : σ = 1 ∨ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R₂ : ℤ)) →
        GoodAt (Mpow hh m k (fun _ => True) (fun W => LogM (W : Mat)) U l) (ofs (up hh m k l y) w) hh := by
      refine hg.imp id fun hg w hw => (hg (fun i => Lz hh ^ l * w i) (fun i => ?_) l (Nat.lt_succ_self l) _
        (upN_ofs_Lz hh m k l (by omega) _ _)).1
      have h1 := pow_mul_le_radL hh l R₂
      have h2 : (0 : ℤ) ≤ Lz hh ^ l := pow_nonneg hL l
      rw [abs_mul, abs_of_nonneg h2]
      refine (mul_le_mul_of_nonneg_left (hw i) h2).trans ?_
      have h3 : Lz hh ^ l * (R₂ : ℤ) = (((2 * hh + 1) ^ l * R₂ : ℕ) : ℤ) := by unfold Lz; push_cast; ring
      rw [h3]
      exact_mod_cast h1
    refine Qlin_agreeP (hM.shift (fun i => Lz hh * v i) _ hw) hh le_rfl (hsm l (by omega)) (hsm' l (by omega))
      (fun w hw' μ => ?_) κ (hgw.imp id fun hg => ⟨hg _ fun i => ?_, ?_⟩)
    · rw [ofs_ofs, ofs_ofs]
      refine hQ (fun i => Lz hh * v i + w i) (fun i => ?_) μ
      have h1 := hw i
      have h2 := hw' i
      exact (abs_add_le _ _).trans (by omega)
    · unfold cPlus
      rw [ofs_ofs]
      refine hg _ fun i => ?_
      have h1 := hw i
      have hc : |(Pi.single κ ((2 * hh + 1 : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((2 * hh + 1 : ℕ) : ℤ) := by
        by_cases hi : i = κ
        · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
        · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by push_cast at h1 hc ⊢; omega)
    · have := hw i; omega

end Comp

end GridMaps
end CoreLean
