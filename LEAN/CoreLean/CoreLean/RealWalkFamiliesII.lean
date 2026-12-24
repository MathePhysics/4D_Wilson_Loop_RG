module

public import CoreLean.RealWalkFamiliesI
public import CoreLean.AnalyticConj
public import CoreLean.WalkProductII

@[expose] public section

/-!
# `lem:real-walk-families`: real versions of families of walk terms

BALABAN_CORE.tex, l. 9762. For a family `(𝒦_ι)` of walk terms on conjugation invariant local domains, between objects
with values in `𝔤^c`, `𝒦^♯_ι(q) = ½(𝒦_ι(q) + \overline{𝒦_ι(q̄)})`, `\bar{𝒦}μ = (𝒦μ^*)^*`:

* `ObjKind.ConjStr.starL`: the adjoint `f ↦ f^*` of a kind as an antilinear continuous map; `conjOp`: `𝒦 ↦ \bar{𝒦}`,
  an antilinear continuous map of the operators;
* `starQL`, `projQ`: the adjoint of the entries `(A', K, ψ, p)` (antilinear) and their projection onto `𝔤^c` (linear);
* `conj_holo`: `w ↦ \overline{𝒦_ι(\overline{q(w)})}` is holomorphic along `w ↦ q(w) = e^{ia₀(A' + φ₁w)}U, …`: it is the
  conjugate (`AnalyticConj.analyticAt_conj`) of `y ↦ 𝒦_ι(e^{ia₀(A'^* + y₁)}Ū, …)`, holomorphic on the subspace by (W2);
* `real_family`: `(𝒦^♯_ι)` is a family of walk terms with the same walks, numbers, and constants: (W1) by
  `[f^*]_{y;Ū} = [f]_{y;U}`, (W2) by `conj_holo` and `\overline{q^u} = q̄^{ū}`; `real_values`: at a real quadruple the
  terms map the objects with values in `𝔤` to such objects; `real_expansion`: an expansion of an operator `𝒦` which
  maps the objects with values in `𝔤` to such objects gives an expansion `Σ𝒦^♯_ι = 𝒦` on the objects with values in
  `𝔤^c`, since `\bar{𝒦} = 𝒦` there;
* `RealWalkFamiliesStatementT`, `real_walk_families`: the lemma, stated on the local domains which the walk lemmata
  use (`QvT`, `QXT`, `QGamXT`; `Qv` is defective, FINDINGS 9 Dec 2026), with the properties of the block norms which
  the proof uses (`IsBlockNorm`, `IsSeminormKind` of the output kind) and `G.LieInput` (`𝔤^c` a complex subspace).
-/

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ConjAlgebra AnalyticConj

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Fsp" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-! ### The adjoints as antilinear maps -/

section Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : ObjKind (N := N) (S := S) E}

/-- The adjoint of a kind as an antilinear continuous map. -/
def ObjKind.ConjStr.starL (c : κ.ConjStr) : E →L⋆[ℂ] E where
  toFun := c.star
  map_add' := c.star_add
  map_smul' := c.star_smul
  cont := c.cont

@[simp] lemma ObjKind.ConjStr.starL_apply (c : κ.ConjStr) (f : E) : c.starL f = c.star f := rfl

end Star

section ConjOp

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}

/-- The operator `\bar{𝒦}μ = (𝒦μ^*)^*`, complex linear. -/
def conjOpFun (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (T : E₁ →L[ℂ] E₂) : E₁ →L[ℂ] E₂ :=
  (c₂.starL.comp (T.comp c₁.starL : E₁ →L⋆[ℂ] E₂) : E₁ →L[ℂ] E₂)

@[simp] lemma conjOpFun_apply (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (T : E₁ →L[ℂ] E₂) (f : E₁) :
    conjOpFun c₁ c₂ T f = c₂.star (T (c₁.star f)) := rfl

/-- **The conjugation of operators** `𝒦 ↦ \bar{𝒦}`, an antilinear continuous map. -/
def conjOp (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) : (E₁ →L[ℂ] E₂) →L⋆[ℂ] (E₁ →L[ℂ] E₂) :=
  LinearMap.mkContinuous
    ({ toFun := conjOpFun c₁ c₂
       map_add' := fun T T' => by ext f; simp [c₂.star_add]
       map_smul' := fun a T => by ext f; simp [c₂.star_smul] } :
      (E₁ →L[ℂ] E₂) →ₛₗ[starRingEnd ℂ] (E₁ →L[ℂ] E₂))
    (‖c₂.starL‖ * ‖c₁.starL‖) fun T => by
      show ‖c₂.starL.comp (T.comp c₁.starL : E₁ →L⋆[ℂ] E₂)‖ ≤ _
      calc ‖c₂.starL.comp (T.comp c₁.starL : E₁ →L⋆[ℂ] E₂)‖ ≤ ‖c₂.starL‖ * ‖(T.comp c₁.starL : E₁ →L⋆[ℂ] E₂)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖c₂.starL‖ * (‖T‖ * ‖c₁.starL‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = _ := by ring

@[simp] lemma conjOp_apply (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (T : E₁ →L[ℂ] E₂) (f : E₁) :
    conjOp c₁ c₂ T f = c₂.star (T (c₁.star f)) := rfl

end ConjOp

/-! ### The `𝔤^c`-valued entries -/

section Entries

variable {G : GaugeGroup N}

lemma starQ_add (v v' : Fsp) : starQ (v + v') = starQ v + starQ v' := by
  simp only [starQ, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.conjTranspose_add]
  rfl

lemma starQ_smul (c : ℂ) (v : Fsp) : starQ (c • v) = (starRingEnd ℂ c) • starQ v := by
  simp only [starQ, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.conjTranspose_smul]
  rfl

lemma lieCQuad_starQ {v : Fsp} (hv : LieCQuad G v) : LieCQuad G (starQ v) :=
  ⟨fun μ x => CoreLean.GaugeGroup.conjTranspose_mem_lieC (hv.1 μ x), fun μ ν x => CoreLean.GaugeGroup.conjTranspose_mem_lieC (hv.2.1 μ ν x),
    fun x => CoreLean.GaugeGroup.conjTranspose_mem_lieC (hv.2.2.1 x), fun μ x => CoreLean.GaugeGroup.conjTranspose_mem_lieC (hv.2.2.2 μ x)⟩

/-- The adjoint of the entries, an antilinear continuous map. -/
def starQL : Fsp →L⋆[ℂ] Fsp where
  toFun := starQ
  map_add' := starQ_add
  map_smul' := starQ_smul
  cont := by unfold starQ; fun_prop

/-- `𝔤^c` is closed under sums. -/
lemma lieCQuad_add (hG : G.LieInput) {x y : Fsp} (hx : LieCQuad G x) (hy : LieCQuad G y) : LieCQuad G (x + y) :=
  ⟨fun μ z => (G.lieCSubmodule hG).add_mem (hx.1 μ z) (hy.1 μ z),
    fun μ ν z => (G.lieCSubmodule hG).add_mem (hx.2.1 μ ν z) (hy.2.1 μ ν z),
    fun z => (G.lieCSubmodule hG).add_mem (hx.2.2.1 z) (hy.2.2.1 z),
    fun μ z => (G.lieCSubmodule hG).add_mem (hx.2.2.2 μ z) (hy.2.2.2 μ z)⟩

/-- `𝔤^c` is closed under differences. -/
lemma lieCQuad_sub (hG : G.LieInput) {x y : Fsp} (hx : LieCQuad G x) (hy : LieCQuad G y) : LieCQuad G (x - y) :=
  ⟨fun μ z => (G.lieCSubmodule hG).sub_mem (hx.1 μ z) (hy.1 μ z),
    fun μ ν z => (G.lieCSubmodule hG).sub_mem (hx.2.1 μ ν z) (hy.2.1 μ ν z),
    fun z => (G.lieCSubmodule hG).sub_mem (hx.2.2.1 z) (hy.2.2.1 z),
    fun μ z => (G.lieCSubmodule hG).sub_mem (hx.2.2.2 μ z) (hy.2.2.2 μ z)⟩

/-- **The projection of the entries onto `𝔤^c`**, componentwise `π` (`def:group`(iii)). -/
def projQ (hG : G.LieInput) : Fsp →ₗ[ℂ] Fsp where
  toFun x := (fun μ z => piProj hG (x.1 μ z), fun μ ν z => piProj hG (x.2.1 μ ν z),
    fun z => piProj hG (x.2.2.1 z), fun μ z => piProj hG (x.2.2.2 μ z))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, proj_add]
    rfl
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, proj_smul, RingHom.id_apply]
    rfl

lemma projQ_mem (hG : G.LieInput) (x : Fsp) : LieCQuad G (projQ (S := S) hG x) :=
  ⟨fun _ _ => proj_mem hG _, fun _ _ _ => proj_mem hG _,
    fun _ => proj_mem hG _, fun _ _ => proj_mem hG _⟩

lemma projQ_self (hG : G.LieInput) {x : Fsp} (hx : LieCQuad G x) : projQ (S := S) hG x = x := by
  show (_, _, _, _) = x
  rw [show (fun μ z => piProj hG (x.1 μ z)) = x.1 from
      funext fun μ => funext fun z => RelativeAverage.piProj_self hG (hx.1 μ z),
    show (fun μ ν z => piProj hG (x.2.1 μ ν z)) = x.2.1 from
      funext fun μ => funext fun ν => funext fun z => RelativeAverage.piProj_self hG (hx.2.1 μ ν z),
    show (fun z => piProj hG (x.2.2.1 z)) = x.2.2.1 from
      funext fun z => RelativeAverage.piProj_self hG (hx.2.2.1 z),
    show (fun μ z => piProj hG (x.2.2.2 μ z)) = x.2.2.2 from
      funext fun μ => funext fun z => RelativeAverage.piProj_self hG (hx.2.2.2 μ z)]

end Entries

/-! ### The real version of a family -/

section Family

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
variable {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}

/-- **The holomorphy of the conjugate term** along the families `w ↦ q(w)` of (W2): with the projection `π` of the
entries onto `𝔤^c`, `x ↦ 𝒦_ι(e^{ia₀(A'^* + πx₁)}Ū, K^* + πx₂, …)` is holomorphic by (W2), so its conjugate
`y ↦ \overline{𝒦_ι(\overline{⋯})}` is holomorphic (`analyticAt_conj`), and along `y = φw` it is the conjugate term,
`φw` having values in `𝔤^c`. -/
lemma conj_holo (hG : G.LieInput) (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (h𝔔 : ConjInvariant 𝔔)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (ι : I) (U : Config N (SequenceAverages.N0 S)) (v : Fsp)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (φ : W →L[ℂ] Fsp) (hv : ∀ w, LieCQuad G (v + φ w))
    (hadm : Admissible hD RW 𝔔 (ω ι).X (Quad.move U v)) :
    AnalyticAt ℂ (fun w => conjOp c₁ c₂ (K ι (Quad.move U (v + φ w)).conj)) 0 := by
  have hv0 : LieCQuad G v := by have := hv 0; rwa [map_zero, add_zero] at this
  have hφ : ∀ w, LieCQuad G (φ w) := fun w => by
    have := lieCQuad_sub hG (hv w) hv0
    rwa [add_sub_cancel_left] at this
  have hsv : LieCQuad G (starQ v) := lieCQuad_starQ hv0
  set P : Fsp →L[ℂ] Fsp := LinearMap.toContinuousLinearMap (projQ (S := S) hG)
  have hP : ∀ x, P x = projQ (S := S) hG x := fun _ => rfl
  have hg := hK.holo ι (conjCfg U) (starQ v) P (fun x => lieCQuad_add hG hsv (by rw [hP]; exact projQ_mem hG x))
    (by rw [← conj_move]; exact Admissible.conj h𝔔 hadm)
  have h2 := analyticAt_conj (starQL (S := S) (N := N)) (conjOp c₁ c₂)
    (f := fun x : Fsp => K ι (Quad.move (conjCfg U) (starQ v + P x))) (x := 0)
    (by rw [map_zero]; exact hg)
  refine (h2.comp_of_eq (φ.analyticAt 0) (map_zero φ)).congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply]
  have e : P (starQL (φ w)) = starQ (φ w) := by
    rw [hP]; exact projQ_self hG (lieCQuad_starQ (hφ w))
  show conjOp c₁ c₂ (K ι (Quad.move (conjCfg U) (starQ v + P (starQL (φ w))))) = _
  rw [e, conj_move, starQ_add]

/-- The block norm of the adjoint at `Ū` is the block norm at `U`. -/
lemma blk_star_conj (c : κ₂.ConjStr) (U : Config N (SequenceAverages.N0 S)) (g : E₂) (y : Bp S) :
    κ₂.blk U (c.star g) y = κ₂.blk (conjCfg U) g y := by
  have h := c.blk_star (conjCfg U) g y
  rwa [conjCfg_eq, conjCfg_eq, conjC_conjC] at h

/-- The block norm of `½(a + b^*)` is at most `½([a]_{y;U} + [b]_{y;Ū})`. -/
lemma blk_half_le (hκ₂ : κ₂.IsBlockNorm) (hκ₂s : κ₂.IsSeminormKind) (c : κ₂.ConjStr)
    (U : Config N (SequenceAverages.N0 S)) (a g : E₂) (y : Bp S) :
    κ₂.blk U ((1 / 2 : ℂ) • (a + c.star g)) y ≤ (1 / 2) * (κ₂.blk U a y + κ₂.blk (conjCfg U) g y) := by
  rw [hκ₂.smul, ← blk_star_conj c U g y]
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hn]
  exact mul_le_mul_of_nonneg_left (hκ₂s.add_le U a (c.star g) y) (by norm_num)

/-- The terms `𝒦^♯_ι(q) = ½(𝒦_ι(q) + \overline{𝒦_ι(q̄)})`. -/
def realTerm (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (K : I → Quad S N → E₁ →L[ℂ] E₂) (ι : I) (Φ : Quad S N) :
    E₁ →L[ℂ] E₂ :=
  (1 / 2 : ℂ) • (K ι Φ + conjOp c₁ c₂ (K ι Φ.conj))

lemma realTerm_apply (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (K : I → Quad S N → E₁ →L[ℂ] E₂) (ι : I)
    (Φ : Quad S N) (f : E₁) :
    realTerm c₁ c₂ K ι Φ f = (1 / 2 : ℂ) • (K ι Φ f + c₂.star (K ι Φ.conj (c₁.star f))) := rfl

/-- **`(𝒦^♯_ι)` is a family of walk terms** on the same local domains, with the same walks, numbers, and constants. -/
theorem real_family (hG : G.LieInput) (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₂s : κ₂.IsSeminormKind) (h𝔔 : ConjInvariant 𝔔) (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b (realTerm c₁ c₂ K) where
  b_nonneg := hK.b_nonneg
  reads_last ι Φ hΦ f := by
    have hΦ' := Admissible.conj h𝔔 hΦ
    have hA : K ι Φ f = K ι Φ (κ₁.rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) f) := hK.reads_last ι Φ hΦ f
    have hB : K ι Φ.conj (c₁.star f) =
        K ι Φ.conj (c₁.star (κ₁.rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) f)) := by
      rw [← c₁.rest_star, ← hK.reads_last ι Φ.conj hΦ' (c₁.star f)]
    rw [realTerm_apply, realTerm_apply, hA, hB]
  vanishes_first ι Φ hΦ f y hy := by
    refine le_antisymm ?_ (hκ₂.nonneg _ _ _)
    rw [realTerm_apply]
    refine (blk_half_le hκ₂ hκ₂s c₂ Φ.U _ _ y).trans (le_of_eq ?_)
    rw [hK.vanishes_first ι Φ hΦ f y hy]
    have h := hK.vanishes_first ι Φ.conj (Admissible.conj h𝔔 hΦ) (c₁.star f) y hy
    simp only [Quad.conj] at h ⊢
    rw [h]
    norm_num
  bound ι Φ hΦ f y hy := by
    rw [realTerm_apply]
    refine (blk_half_le hκ₂ hκ₂s c₂ Φ.U _ _ y).trans ?_
    have h1 := hK.bound ι Φ hΦ f y hy
    have h2 := hK.bound ι Φ.conj (Admissible.conj h𝔔 hΦ) (c₁.star f) y hy
    have e : ∀ y', κ₁.blk Φ.conj.U (c₁.star f) y' = κ₁.blk Φ.U f y' := fun y' => c₁.blk_star Φ.U f y'
    simp only [e] at h2
    have h2' : κ₂.blk (conjCfg Φ.U) (K ι Φ.conj (c₁.star f)) y ≤ _ := h2
    linarith
  local_quad ι Φ Φ' h := by
    unfold realTerm
    rw [hK.local_quad ι Φ Φ' h, hK.local_quad ι Φ.conj Φ'.conj h.conj]
  holo ι U v W _ _ φ hv hadm := by
    unfold realTerm
    exact ((hK.holo ι U v φ hv hadm).add (conj_holo hG c₁ c₂ h𝔔 hK ι U v φ hv hadm)).const_smul (c := (1 / 2 : ℂ))
  covariant ι Φ u hu hΦ hΦu f := by
    obtain ⟨T, hT⟩ := hκ₂s.act_clm u
    have hΦ' := Admissible.conj h𝔔 hΦ
    have hΦu' : Admissible hD RW 𝔔 (ω ι).X (Φ.conj.gauge (conjGauge u)) := by
      rw [← Quad.conj_gauge]; exact Admissible.conj h𝔔 hΦu
    have h1 := hK.covariant ι Φ u hu hΦ hΦu f
    have h2 := hK.covariant ι Φ.conj (conjGauge u) (conjGauge_mem hu) hΦ' hΦu' (c₁.star f)
    have hs1 : c₁.star (κ₁.act u f) = κ₁.act (conjGauge u) (c₁.star f) := (c₁.act_star u f).symm
    have hs2 : ∀ Y, c₂.star (κ₂.act (conjGauge u) Y) = κ₂.act u (c₂.star Y) := fun Y => by
      have := c₂.act_star (conjGauge u) Y
      rw [conjGauge_conjGauge] at this
      exact this.symm
    rw [realTerm_apply, realTerm_apply, Quad.conj_gauge, hs1, h1, h2, hs2, hT, hT, hT, map_smul, map_add]
  majorant := hK.majorant

/-- **At a real quadruple the terms `𝒦^♯_ι` map the objects with values in `𝔤` to such objects**: there
`𝒦^♯_ιμ = ½(𝒦_ιμ + (𝒦_ιμ)^*)`. -/
theorem real_values (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (hKlie : ∀ ι Φ f, f ∈ c₁.lieC → K ι Φ f ∈ c₂.lieC)
    (ι : I) (Φ : Quad S N) (hΦ : Φ.conj = Φ) (f : E₁) (hf : f ∈ c₁.lieC) (hs : c₁.star f = f) :
    realTerm c₁ c₂ K ι Φ f ∈ c₂.lieC ∧ c₂.star (realTerm c₁ c₂ K ι Φ f) = realTerm c₁ c₂ K ι Φ f := by
  rw [realTerm_apply, hΦ, hs]
  have hK1 := hKlie ι Φ f hf
  refine ⟨c₂.lieC.smul_mem _ (c₂.lieC.add_mem hK1 (c₂.lieC_star _ hK1)), ?_⟩
  rw [c₂.star_smul, c₂.star_add, c₂.star_star, add_comm, map_div₀, map_one, map_ofNat]

/-- **`\bar{𝒦} = 𝒦` on the objects with values in `𝔤^c`** for a complex linear `𝒦` which maps the objects with values
in `𝔤` to such objects: `μ = μ₁ + iμ₂` with `μ₁`, `μ₂` with values in `𝔤`, and `𝒦(μ^*)^* = 𝒦μ₁ + i𝒦μ₂`. -/
lemma conj_eq_of_real (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (Kop : E₁ →L[ℂ] E₂)
    (hreal : ∀ f ∈ c₁.lieC, c₁.star f = f → Kop f ∈ c₂.lieC ∧ c₂.star (Kop f) = Kop f) (f : E₁)
    (hf : f ∈ c₁.lieC) : c₂.star (Kop (c₁.star f)) = Kop f := by
  show c₂.starL (Kop (c₁.starL f)) = Kop f
  have hss : ∀ x, c₁.starL (c₁.starL x) = x := c₁.star_star
  have hsf : c₁.starL f ∈ c₁.lieC := c₁.lieC_star f hf
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have hhalfI : (starRingEnd ℂ) ((1 / 2 : ℂ) * Complex.I) = -((1 / 2 : ℂ) * Complex.I) := by
    rw [map_mul, hhalf, Complex.conj_I]; ring
  have hII : Complex.I * ((1 / 2 : ℂ) * Complex.I) = -(1 / 2 : ℂ) := by
    rw [← mul_assoc, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
  -- `μ = μ₁ + iμ₂` with `μ₁ = ½(μ + μ^*)`, `μ₂ = (i/2)(μ^* - μ)`, both with values in `𝔤`
  have hdec : f = (1 / 2 : ℂ) • (f + c₁.starL f) + Complex.I • (((1 / 2 : ℂ) * Complex.I) • (c₁.starL f - f)) := by
    rw [smul_smul, hII]; module
  have hdec' : c₁.starL f =
      (1 / 2 : ℂ) • (f + c₁.starL f) - Complex.I • (((1 / 2 : ℂ) * Complex.I) • (c₁.starL f - f)) := by
    rw [smul_smul, hII]; module
  set f₁ : E₁ := (1 / 2 : ℂ) • (f + c₁.starL f)
  set f₂ : E₁ := ((1 / 2 : ℂ) * Complex.I) • (c₁.starL f - f)
  have hr1 : c₁.starL f₁ = f₁ := by
    simp only [f₁, map_smulₛₗ, map_add, hss, hhalf]; rw [add_comm]
  have hr2 : c₁.starL f₂ = f₂ := by
    simp only [f₂, map_smulₛₗ, map_sub, hss, hhalfI]; module
  have hl1 : f₁ ∈ c₁.lieC := c₁.lieC.smul_mem _ (c₁.lieC.add_mem hf hsf)
  have hl2 : f₂ ∈ c₁.lieC := c₁.lieC.smul_mem _ (c₁.lieC.sub_mem hsf hf)
  clear_value f₁ f₂
  have k1 : c₂.starL (Kop f₁) = Kop f₁ := (hreal f₁ hl1 hr1).2
  have k2 : c₂.starL (Kop f₂) = Kop f₂ := (hreal f₂ hl2 hr2).2
  rw [hdec', map_sub, map_smul, map_sub, map_smulₛₗ, k1, k2, Complex.conj_I]
  conv_rhs => rw [hdec, map_add, map_smul]
  module

/-- **The real version of an expansion is an expansion** of the same operator on the objects with values in `𝔤^c`, at a
real quadruple at which the operator maps the objects with values in `𝔤` to such objects. -/
theorem real_expansion (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (Φ : Quad S N) (hΦ : Φ.conj = Φ)
    (Kop : E₁ →L[ℂ] E₂) (hexp : IsWalkExpansion K Φ Kop)
    (hreal : ∀ f ∈ c₁.lieC, c₁.star f = f → Kop f ∈ c₂.lieC ∧ c₂.star (Kop f) = Kop f) (f : E₁)
    (hf : f ∈ c₁.lieC) : HasSum (fun ι => realTerm c₁ c₂ K ι Φ f) (Kop f) := by
  have h2 := c₂.starL.hasSum (hexp (c₁.star f))
  have h3 := ((hexp f).add h2).const_smul (1 / 2 : ℂ)
  have key := conj_eq_of_real c₁ c₂ Kop hreal f hf
  simp only [ObjKind.ConjStr.starL_apply, key] at h3
  have e : (1 / 2 : ℂ) • (Kop f + Kop f) = Kop f := by module
  rw [e] at h3
  refine h3.congr_fun fun ι => ?_
  rw [realTerm_apply, hΦ]

end Family

/-! ### The lemma -/

section Statement

variable {ΩD : Set (Tor (ellT S.L S.mT))}

variable (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) in
/-- **`lem:real-walk-families`** (core l. 9762), on the local domains which the walk lemmata use.
(i) For a gauge field `U` (values in `G`), `\overline{(e^{ia₀A''}U, K, ψ, p)} = (e^{ia₀A''^*}U, K^*, ψ^*, p^*)`; the
families `𝔔_w`, `𝔔_u`, `𝔔^γ_v`, `𝔔_Y`, `𝔔_X`, `𝔔_Γ`, `𝔔'_Γ`, `𝔔_{ΓX}` (with any numbers) are conjugation invariant; and for
a conjugation invariant family the conjugate of an admissible quadruple is admissible.
(ii) For a family of walk terms on conjugation invariant local domains with the constants `(B, p, δ)`, between objects
with values in `𝔤^c` (an output kind with the properties of `def:block-bounds` which the proof uses), the operators
`𝒦^♯_ι(q) = ½(𝒦_ι(q) + \overline{𝒦_ι(q̄)})` form a family of walk terms on the same local domains with the same walks,
numbers, and constants; at a real quadruple they map the objects with values in `𝔤` to such objects; and if the family
is an expansion of `𝒦` at a real quadruple on `T^{(0)}` at which `𝒦` maps the objects with values in `𝔤` to such
objects, so is `(𝒦^♯_ι)`, on the objects with values in `𝔤^c`. -/
def RealWalkFamiliesStatementT (G : GaugeGroup N) : Prop :=
  -- (i)
  (∀ (U : Config N (SequenceAverages.N0 S)) (v : Fsp), (∀ μ x, U μ x ∈ G.carrier) →
    (Quad.move U v).conj = Quad.move U (starQ v)) ∧
  (∀ (ccube cE cGam cGam' cw γ β : ℝ) (RX RW' n : ℕ),
    ConjInvariant (Qw (hM := hM) (hR := hR) (N := N) G cw) ∧
    ConjInvariant (Qu (hM := hM) (hR := hR) (N := N) G ccube) ∧
    ConjInvariant (QvT (hM := hM) (hR := hR) (N := N) G ccube γ β) ∧
    ConjInvariant (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) ∧
    ConjInvariant (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ∧
    ConjInvariant (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) ∧
    ConjInvariant (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW' n cGam') ∧
    ConjInvariant (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW' n cGam' γ β)) ∧
  (∀ 𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N), ConjInvariant 𝔔 →
    ∀ Y Φ, Admissible hD RW 𝔔 Y Φ → Admissible hD RW 𝔔 Y Φ.conj) ∧
  -- (ii)
  ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂) (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr),
    κ₂.IsBlockNorm → κ₂.IsSeminormKind →
  ∀ 𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N), ConjInvariant 𝔔 →
  ∀ (B : ℝ) (p : ℤ) (δ : ℝ) {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E₁ →L[ℂ] E₂),
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K → (∀ ι Φ f, f ∈ c₁.lieC → K ι Φ f ∈ c₂.lieC) →
  ∃ K' : I → Quad S N → E₁ →L[ℂ] E₂,
    (∀ ι Φ f, K' ι Φ f = (1 / 2 : ℂ) • (K ι Φ f + c₂.star (K ι Φ.conj (c₁.star f)))) ∧
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K' ∧
    (∀ ι Φ, Φ.conj = Φ → ∀ f ∈ c₁.lieC, c₁.star f = f →
      K' ι Φ f ∈ c₂.lieC ∧ c₂.star (K' ι Φ f) = K' ι Φ f) ∧
    ∀ (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂), Φ.conj = Φ → Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion K Φ Kop →
      (∀ f ∈ c₁.lieC, c₁.star f = f → Kop f ∈ c₂.lieC ∧ c₂.star (Kop f) = Kop f) →
      ∀ f ∈ c₁.lieC, HasSum (fun ι => K' ι Φ f) (Kop f)

/-- **`lem:real-walk-families`.** -/
theorem real_walk_families (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (G : GaugeGroup N) (hG : G.LieInput) :
    RealWalkFamiliesStatementT hD RW G := by
  refine ⟨fun U v hU => by rw [conj_move, conjCfg_of_gauge hU], fun ccube cE cGam cGam' cw γ β RX RW' n =>
    ⟨Qw_conj G, Qu_conj G, QvT_conj G, QY_conj G, QXT_conj G, QGam_conj G, QGam'_conj G, QGamXT_conj G⟩,
    fun 𝔔 h𝔔 Y Φ h => Admissible.conj h𝔔 h, ?_⟩
  intro E₁ E₂ _ _ _ _ κ₁ κ₂ c₁ c₂ hκ₂ hκ₂s 𝔔 h𝔔 B p δ I ω b K hK hKlie
  exact ⟨realTerm c₁ c₂ K, fun ι Φ f => realTerm_apply c₁ c₂ K ι Φ f,
    real_family hG c₁ c₂ hκ₂ hκ₂s h𝔔 hK, fun ι Φ hΦ f hf hs => real_values c₁ c₂ hKlie ι Φ hΦ f hf hs,
    fun Φ Kop hΦ _ hexp hreal f hf => real_expansion c₁ c₂ Φ hΦ Kop hexp hreal f hf⟩

end Statement

end WalkFamilies

end CoreLean
