/-
`lem:vector-commutator`(iii) of BALABAN_CORE.tex, the statements (i) and (iv) of `lem:walk-units` for `F = h_□G_□h_□` on
`1`-forms, as statements about the operator: `G` is a linear operator on the `1`-forms of the fine model, and the local
bounds of `G_□` which the proof of `lem:walk-units` uses (`thm:propagators`(iv)–(vi) in the form (viii) for the local
sequence, `lem:cube-small-field`(iii), with the factors of `eq:unit-neighbourhood`) are the hypotheses on `G`, quantified
over the sources supported in a block and bounded there. "The identities and the commutator are applied to the components;
and a `1`-form supported in a block is one whose components are."

* `SuppIn`, `BddBy`, `restr`, `D1L`: the support and the bound of a `1`-form, its restriction to a set, a difference on the
  components; `split_eq`, `split_bound`: a source supported in the union of disjoint blocks is the sum of its restrictions,
  and a subadditive quantity of `T` applied to it is at most the number of blocks times the bound of one;
* (i): `op_i_DF` (`2C_hBa_y𝗊‖λ‖_∞`), `op_i_FD` (`(1 + 2N_cC_hE_u)Ba_y𝗊‖λ‖_∞`, the source `μ = (∂_𝒟h)T_𝒟λ` split into the
  restrictions to the at most `N_c` blocks which meet its support), `op_i_Lap` (`(1 + 4C_h + 12C_hLE_u)B𝗊‖λ‖_∞`, the commutator
  `[h_□, Δ_𝐔]` with the bound of `lem:walk-factor`(ii));
* `n2`: the `L²` norm of a `1`-form; (iv): `op_iv_F` (`a_y²`), `op_iv_DF` (`2C_ha_y`), `op_iv_FD` (`(1 + 2N_cC_hE_u)a_y`),
  `op_iv_DDF` (`4C_h`, the expansion of `𝒟𝒟'(hv)` in four terms), `op_iv_DFD` (`6N_cC_h²E_u`, `v = v₁ - v₂`), `op_iv_FDD`
  (`4C_h`, by transposition: the symmetry of `F` and the adjoints of the differences for the pairing, and `op_iv_DDF` with
  `y` and `y'` exchanged).
-/
import CoreLean.VecWalkUnits
import CoreLean.WalkUnitsL2SW2
import CoreLean.WalkUnits

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal
namespace VecUnits

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Fin 4 → Site n → Mat

/-! ### Supports, bounds, restrictions -/

/-- `l` vanishes outside `A`. -/
def SuppIn (A : Set (Site n)) (l : F1) : Prop := ∀ μ z, z ∉ A → l μ z = 0

/-- `|l| ≤ Λ` at every site. -/
def BddBy (Λ : ℝ) (l : F1) : Prop := ∀ μ z, hs (l μ z) ≤ Λ

open Classical in
/-- The restriction of `l` to `A`. -/
def restr (A : Set (Site n)) (l : F1) : F1 := fun μ z => if z ∈ A then l μ z else 0

/-- A difference of either kind on the components. -/
def D1L (b : Bool) (U : Config N n) (κ : Fin 4) : Module.End ℂ F1 :=
  LinearMap.pi fun μ => DdL b U κ ∘ₗ LinearMap.proj μ

lemma D1L_apply (b : Bool) (U : Config N n) (κ : Fin 4) (l : F1) : D1L b U κ l = fun μ => Dd b U κ (l μ) := rfl

lemma hs_rsmul (c : ℝ) (Z : Mat) : hs (((c : ℝ) : ℂ) • Z) = |c| * hs Z := by
  rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]

lemma restr_supp (A : Set (Site n)) (l : F1) : SuppIn A (restr A l) := by
  intro μ z hz
  simp [restr, hz]

lemma restr_bdd {Λ : ℝ} (hΛ : 0 ≤ Λ) {l : F1} (hl : BddBy Λ l) (A : Set (Site n)) : BddBy Λ (restr A l) := by
  intro μ z
  unfold restr
  split_ifs
  · exact hl μ z
  · rw [RegularAverages.hs_zero']; exact hΛ

lemma HL_supp (h : Site n → ℝ) {A : Set (Site n)} {l : F1} (hl : SuppIn A l) : SuppIn A (HL h l) := by
  intro μ z hz
  simp only [HL_apply, hmul, hl μ z hz, smul_zero]

lemma HL_bdd (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {Λ : ℝ} {l : F1} (hl : BddBy Λ l) : BddBy Λ (HL h l) :=
  fun μ z => (hs_hmul_le h hh1 (l μ) z).trans (hl μ z)

lemma HL_mul (g h : Site n → ℝ) (f : F1) : HL g (HL h f) = HL (fun z => g z * h z) f := by
  funext μ z
  simp only [HL_apply, hmul, smul_smul]
  push_cast
  rfl

/-- **A source supported in the union of disjoint blocks is the sum of its restrictions to them.** -/
lemma split_eq {ι : Type*} (I : Finset ι) (Bk : ι → Set (Site n))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Bk i) (Bk j)) (l : F1)
    (hsupp : ∀ μ z, (∀ i ∈ I, z ∉ Bk i) → l μ z = 0) : l = ∑ i ∈ I, restr (Bk i) l := by
  classical
  funext μ z
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases hz : ∃ i ∈ I, z ∈ Bk i
  · obtain ⟨i, hi, hzi⟩ := hz
    rw [Finset.sum_eq_single i]
    · simp [restr, hzi]
    · intro j hj hji
      have : z ∉ Bk j := fun hzj => Set.disjoint_left.1 (hdisj j hj i hi hji) hzj hzi
      simp [restr, this]
    · intro h; exact absurd hi h
  · push_neg at hz
    rw [hsupp μ z hz]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [restr, hz i hi]

/-- **The bound of a source split into the restrictions to at most `|I|` blocks.** -/
lemma split_bound {ι : Type*} (I : Finset ι) (Bk : ι → Set (Site n))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Bk i) (Bk j)) (p : F1 → ℝ) (hp0 : p 0 = 0)
    (hpadd : ∀ f g, p (f + g) ≤ p f + p g) (T : Module.End ℂ F1) (l : F1)
    (hsupp : ∀ μ z, (∀ i ∈ I, z ∉ Bk i) → l μ z = 0) {K : ℝ} (hK : ∀ i ∈ I, p (T (restr (Bk i) l)) ≤ K) :
    p (T l) ≤ I.card * K := by
  rw [split_eq I Bk hdisj l hsupp, map_sum]
  refine (Finset.le_sum_of_subadditive p hp0.le hpadd I _).trans ?_
  have := Finset.sum_le_card_nsmul I _ K hK
  simpa [nsmul_eq_mul] using this

lemma site_p0 (ν : Fin 4) (x : Site n) : (fun f : F1 => hs (f ν x)) 0 = 0 := by
  simp only [Pi.zero_apply, RegularAverages.hs_zero']

lemma site_padd (ν : Fin 4) (x : Site n) (f g : F1) :
    (fun f : F1 => hs (f ν x)) (f + g) ≤ (fun f : F1 => hs (f ν x)) f + (fun f : F1 => hs (f ν x)) g := by
  simp only [Pi.add_apply]; exact hs_add_le _ _

lemma Tsh_eq_zero (b : Bool) (U : Config N n) (κ : Fin 4) (w : Site n → Mat) (z : Site n)
    (hw : w (z + sh b κ) = 0) : Tsh b U κ w z = 0 := by
  cases b
  · have e : z - unit n κ = z + sh false κ := by simp [sh, sub_eq_add_neg]
    show Ad _ (w (z - unit n κ)) = 0
    rw [e, hw]; simp [Ad]
  · have e : z + unit n κ = z + sh true κ := by simp [sh]
    show Ad _ (w (z + unit n κ)) = 0
    rw [e, hw]; simp [Ad]

/-- The source `μ = (∂_𝒟h)T_𝒟λ` of the second identity `eq:unit-leibniz`. -/
def muSrc (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) (l : F1) : F1 :=
  fun ν => hmul (fun x => h (x + sh b κ) - h x) (Tsh b U κ (l ν))

/-- `μ` vanishes off the blocks which meet the neighbours of the support of `λ`. -/
lemma muSrc_supp (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) {A : Set (Site n)} {l : F1}
    (hl : SuppIn A l) {ι : Type*} (I : Finset ι) (Bk : ι → Set (Site n))
    (hnb : ∀ z, z + sh b κ ∈ A → ∃ i ∈ I, z ∈ Bk i) :
    ∀ μ z, (∀ i ∈ I, z ∉ Bk i) → muSrc b U κ h l μ z = 0 := by
  intro μ z hz
  have hA : z + sh b κ ∉ A := fun hA => by
    obtain ⟨i, hi, hzi⟩ := hnb z hA
    exact hz i hi hzi
  simp only [muSrc, hmul, Tsh_eq_zero b U κ (l μ) z (hl μ _ hA), smul_zero]

lemma muSrc_bdd (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) {m Λ : ℝ}
    (hm : ∀ z, |h (z + sh b κ) - h z| ≤ m) {l : F1} (hT : ∀ μ z, hs (Tsh b U κ (l μ) z) ≤ 2 * Λ) :
    BddBy (2 * m * Λ) (muSrc b U κ h l) := by
  intro μ z
  have := hs_real_smul_le _ m (hm z) _ (hT μ z)
  simp only [muSrc, hmul]
  linarith

/-! ### (i) -/

/-- **(i), `𝒟Fλ`**: `|(𝒟Fλ)(x)| ≤ B(a_y + m_ha_y²)𝗊‖λ‖_∞ ≤ 2C_hBa_y𝗊‖λ‖_∞`, from the local bounds of `𝒟G` and `G` at `x`. -/
theorem op_i_DF (G : Module.End ℂ F1) (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ)
    (hh1 : ∀ z, |h z| ≤ 1) (A : Set (Site n)) (ν : Fin 4) (x : Site n) {m a Ch B q Λ : ℝ}
    (hm : |h (x + sh b κ) - h x| ≤ m) (hma : m * a ≤ Ch) (hCh : 1 ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hqΛ : 0 ≤ q * Λ)
    (hGv : ∀ s, SuppIn A s → BddBy Λ s → hs (G s ν x) ≤ B * a ^ 2 * (q * Λ))
    (hGd : ∀ s, SuppIn A s → BddBy Λ s → hs (Dd b U κ (G s ν) x) ≤ B * a * (q * Λ))
    (l : F1) (hl : SuppIn A l) (hlb : BddBy Λ l) :
    hs (Dd b U κ (HL h (G (HL h l)) ν) x) ≤ 2 * Ch * B * a * (q * Λ) := by
  have hs1 := HL_supp h hl
  have hb1 := HL_bdd h hh1 hlb
  rw [vec_DF]
  refine vec_units_i_DF (hD := h (x + sh b κ)) (dh := h (x + sh b κ) - h x) (hh1 _) hm hma hCh ha hB hqΛ
    (hGd _ hs1 hb1) (hGv _ hs1 hb1) ?_ (hs_nonneg _) (hs_nonneg _)
  refine (hs_add_le _ _).trans (le_of_eq ?_)
  rw [hs_rsmul, hs_rsmul]

/-- **(i), `F𝒟λ`**: `F𝒟λ = hG𝒟(hλ) - hGμ`; the first term by the bound of `G∇^*`, the second by the bound of `G` on the
restrictions of `μ` (bounded by `2m_h‖λ‖_∞`) to the at most `N_c` blocks which meet its support:
`(1 + 2N_cC_hE_u)Ba_y𝗊‖λ‖_∞`. -/
theorem op_i_FD (G : Module.End ℂ F1) (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ)
    (hh1 : ∀ z, |h z| ≤ 1) (A : Set (Site n)) (ν : Fin 4) (x : Site n) {ι : Type*} (I : Finset ι)
    (Bk : ι → Set (Site n)) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Bk i) (Bk j))
    (hnb : ∀ z, z + sh b κ ∈ A → ∃ i ∈ I, z ∈ Bk i)
    {m a Ch B q Λ Nc Eu : ℝ} (hm : ∀ z, |h (z + sh b κ) - h z| ≤ m) (hma : m * a ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hΛ : 0 ≤ Λ) (hNc : (I.card : ℝ) ≤ Nc) (hEu : 0 ≤ Eu)
    (hGs : ∀ s, SuppIn A s → BddBy Λ s → hs (G (D1L b U κ s) ν x) ≤ B * a * (q * Λ))
    (hGb : ∀ i ∈ I, ∀ s, SuppIn (Bk i) s → BddBy (2 * m * Λ) s →
      hs (G s ν x) ≤ B * a ^ 2 * Eu * (q * (2 * m * Λ)))
    (l : F1) (hl : SuppIn A l) (hlb : BddBy Λ l) (hT : ∀ μ z, hs (Tsh b U κ (l μ) z) ≤ 2 * Λ) :
    hs (HL h (G (HL h (D1L b U κ l))) ν x) ≤ (1 + 2 * Nc * Ch * Eu) * B * a * (q * Λ) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hNc0 : (0 : ℝ) ≤ Nc := (Nat.cast_nonneg _).trans hNc
  rw [D1L_apply, vec_FD]
  simp only [Pi.sub_apply]
  refine (RegularAverages.hs_sub_le' _ _).trans ?_
  have t1 : hs (HL h (G (fun ν => Dd b U κ (hmul h (l ν)))) ν x) ≤ B * a * (q * Λ) := by
    refine (hs_hmul_le h hh1 _ x).trans ?_
    exact hGs _ (HL_supp h hl) (HL_bdd h hh1 hlb)
  have t2 : hs (HL h (G (muSrc b U κ h l)) ν x) ≤ 2 * Nc * B * m * a ^ 2 * Eu * (q * Λ) := by
    refine (hs_hmul_le h hh1 _ x).trans ?_
    have hK0 : 0 ≤ B * a ^ 2 * Eu * (q * (2 * m * Λ)) := by positivity
    have := split_bound I Bk hdisj (fun f : F1 => hs (f ν x)) (site_p0 ν x) (site_padd ν x) G (muSrc b U κ h l)
      (muSrc_supp b U κ h hl I Bk hnb) (K := B * a ^ 2 * Eu * (q * (2 * m * Λ)))
      (fun i hi => hGb i hi _ (restr_supp _ _) (restr_bdd (by positivity) (muSrc_bdd b U κ h hm hT) _))
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right hNc hK0
    nlinarith
  exact vec_units_i_FD hma ha hB (mul_nonneg hq hΛ) hNc0 hEu t1 t2

/-- **(i), `Δ_𝐔Fλ`**: `Δ_𝐔Fλ = hΔ_𝐔v - [h, Δ_𝐔]v`, the first term by the local bound of `Δ_𝐔G`, the commutator by
`lem:walk-factor`(ii) (`12m_h` times the supremum of `|∇_𝐔v|` over `x` and its neighbours plus `4C_h(Ma_j)^{-2}|v(x)|`) and
`eq:unit-neighbourhood`: `(1 + 4C_h + 12C_hLE_u)B𝗊‖λ‖_∞`. -/
theorem op_i_Lap (G Δ : Module.End ℂ F1) (U : Config N n) (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1)
    (A : Set (Site n)) (ν : Fin 4) (x : Site n) (Nb : Set (Site n)) {m a Ch B q Λ L Eu Mi : ℝ}
    (hma : m * a ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B) (hq : 0 ≤ q) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hEu : 0 ≤ Eu)
    (hCh : 0 ≤ Ch) (hMi : Mi * a ^ 2 ≤ 1) (hMi0 : 0 ≤ Mi)
    (hcomm : ∀ w : F1, ∀ Sg Sv : ℝ, (∀ b' κ' μ z, z ∈ Nb → hs (Dd b' U κ' (w μ) z) ≤ Sg) →
      (∀ μ, hs (w μ x) ≤ Sv) → hs ((HL h (Δ w) - Δ (HL h w)) ν x) ≤ 12 * m * Sg + 4 * Ch * Mi * Sv)
    (hGl : ∀ s, SuppIn A s → BddBy Λ s → hs (Δ (G s) ν x) ≤ B * (q * Λ))
    (hGn : ∀ s, SuppIn A s → BddBy Λ s → ∀ b' κ' μ z, z ∈ Nb →
      hs (Dd b' U κ' (G s μ) z) ≤ B * L * a * Eu * (q * Λ))
    (hGv : ∀ s, SuppIn A s → BddBy Λ s → ∀ μ, hs (G s μ x) ≤ B * a ^ 2 * (q * Λ))
    (l : F1) (hl : SuppIn A l) (hlb : BddBy Λ l) :
    hs (Δ (HL h (G (HL h l))) ν x) ≤ (1 + 4 * Ch + 12 * Ch * L * Eu) * B * (q * Λ) := by
  have hs1 := HL_supp h hl
  have hb1 := HL_bdd h hh1 hlb
  set v := G (HL h l)
  have e : Δ (HL h v) = HL h (Δ v) - (HL h (Δ v) - Δ (HL h v)) := by abel
  rw [e, Pi.sub_apply, Pi.sub_apply]
  refine (RegularAverages.hs_sub_le' _ _).trans ?_
  have t1 : hs (HL h (Δ v) ν x) ≤ B * (q * Λ) := (hs_hmul_le h hh1 _ x).trans (hGl _ hs1 hb1)
  have t2 : hs ((HL h (Δ v) - Δ (HL h v)) ν x) ≤ (12 * m * L * a * Eu + 4 * Ch * Mi * a ^ 2) * B * (q * Λ) := by
    refine (hcomm v _ _ (hGn _ hs1 hb1) (hGv _ hs1 hb1)).trans (le_of_eq ?_)
    ring
  exact vec_units_i_Lap hma ha hB (mul_nonneg hq hΛ) hL hEu hCh hMi hMi0 t1 t2

/-! ### The `L²` norm of a `1`-form -/

/-- `‖f‖₂`. -/
def n2 (f : F1) : ℝ := Real.sqrt (∑ p : Fin 4 × Site n, hs2 (f p.1 p.2))

lemma n2_nonneg (f : F1) : 0 ≤ n2 f := Real.sqrt_nonneg _

lemma n2_zero : n2 (0 : F1) = 0 := by
  simp [n2, hs2, ntr]

lemma n2_add (f g : F1) : n2 (f + g) ≤ n2 f + n2 g := by
  set u : EuclideanSpace ℝ (Fin 4 × Site n) := WithLp.toLp 2 (fun p => hs (f p.1 p.2))
  set v : EuclideanSpace ℝ (Fin 4 × Site n) := WithLp.toLp 2 (fun p => hs (g p.1 p.2))
  have hu : ‖u‖ = n2 f := by
    rw [EuclideanSpace.norm_eq]; congr 1
    refine sum_congr rfl fun p _ => ?_
    simp only [u, Real.norm_eq_abs, sq_abs, hs_sq]
  have hv : ‖v‖ = n2 g := by
    rw [EuclideanSpace.norm_eq]; congr 1
    refine sum_congr rfl fun p _ => ?_
    simp only [v, Real.norm_eq_abs, sq_abs, hs_sq]
  have huv : ‖u + v‖ = Real.sqrt (∑ p : Fin 4 × Site n, (hs (f p.1 p.2) + hs (g p.1 p.2)) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    refine sum_congr rfl fun p _ => ?_
    simp only [u, v, Real.norm_eq_abs, sq_abs]; rfl
  rw [← hu, ← hv]
  refine le_trans ?_ (norm_add_le u v)
  rw [huv]
  refine Real.sqrt_le_sqrt (sum_le_sum fun p _ => ?_)
  rw [← hs_sq]
  exact pow_le_pow_left₀ (hs_nonneg _) (hs_add_le _ _) 2

lemma n2_neg (f : F1) : n2 (-f) = n2 f := by
  unfold n2
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.neg_apply]
  rw [← hs_sq, ← hs_sq, show -(f p.1 p.2) = ((-1 : ℝ) : ℂ) • f p.1 p.2 by simp, hs_rsmul]
  simp

lemma n2_sub (f g : F1) : n2 (f - g) ≤ n2 f + n2 g := by
  rw [sub_eq_add_neg]
  exact (n2_add _ _).trans (by rw [n2_neg])

/-- `‖φf‖₂ ≤ c‖f‖₂` for `|φ| ≤ c`. -/
lemma n2_HL_le (φ : Site n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hφ : ∀ z, |φ z| ≤ c) (f : F1) : n2 (HL φ f) ≤ c * n2 f := by
  unfold n2
  have h1 : ∑ p : Fin 4 × Site n, hs2 (HL φ f p.1 p.2) ≤ c ^ 2 * ∑ p : Fin 4 × Site n, hs2 (f p.1 p.2) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p _ => ?_
    simp only [HL_apply, hmul]
    rw [hs2_rsmul]
    have : φ p.2 ^ 2 ≤ c ^ 2 := by
      have := hφ p.2
      nlinarith [abs_nonneg (φ p.2), sq_abs (φ p.2)]
    exact mul_le_mul_of_nonneg_right this (hs2_nonneg _)
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma n2_restr_le (A : Set (Site n)) (f : F1) : n2 (restr A f) ≤ n2 f := by
  unfold n2
  refine Real.sqrt_le_sqrt (sum_le_sum fun p _ => ?_)
  unfold restr
  split_ifs
  · exact le_rfl
  · rw [show hs2 (0 : Mat) = 0 by simp [hs2, ntr]]
    exact hs2_nonneg _

lemma n2w_p0 (ψ : Site n → ℝ) : (fun f : F1 => n2 (HL ψ f)) 0 = 0 := by
  simp only [map_zero, n2_zero]

lemma n2w_padd (ψ : Site n → ℝ) (f g : F1) :
    (fun f : F1 => n2 (HL ψ f)) (f + g) ≤ (fun f : F1 => n2 (HL ψ f)) f + (fun f : F1 => n2 (HL ψ f)) g := by
  simp only [map_add]; exact n2_add _ _

/-- The weights of the local `L²` bounds: functions supported in `D` and bounded by `Ψ`. -/
def IsWt (D : Set (Site n)) (ψ : Site n → ℝ) (Ψ : ℝ) : Prop := (∀ z, z ∉ D → ψ z = 0) ∧ ∀ z, |ψ z| ≤ Ψ

lemma isWt_mul {D : Set (Site n)} {g : Site n → ℝ} {Gg : ℝ} (hg : IsWt D g Gg) (φ : Site n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hφ : ∀ z, z ∈ D → |φ z| ≤ c) : IsWt D (fun z => g z * φ z) (Gg * c) := by
  refine ⟨fun z hz => by simp only [hg.1 z hz, zero_mul], fun z => ?_⟩
  rw [abs_mul]
  by_cases hz : z ∈ D
  · exact mul_le_mul (hg.2 z) (hφ z hz) (abs_nonneg _) ((abs_nonneg _).trans (hg.2 z))
  · rw [hg.1 z hz, abs_zero, zero_mul]
    exact mul_nonneg ((abs_nonneg _).trans (hg.2 z)) hc

/-! ### (iv) -/

/-- **(iv), `gFλ`**: `‖gFλ‖₂ ≤ Ba_y²‖g‖_∞𝗊‖λ‖₂`. -/
theorem op_iv_F (G : Module.End ℂ F1) (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) (A Dy : Set (Site n))
    {a B q Gg : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hGg : 0 ≤ Gg) (g : Site n → ℝ) (hg : IsWt Dy g Gg)
    (hLv : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (G s)) ≤ B * a ^ 2 * Ψ * (q * n2 s))
    (l : F1) (hl : SuppIn A l) :
    n2 (HL g (HL h (G (HL h l)))) ≤ B * a ^ 2 * Gg * (q * n2 l) := by
  rw [HL_mul]
  have hw := isWt_mul hg h zero_le_one (fun z _ => hh1 z)
  rw [mul_one] at hw
  refine (hLv _ _ hw _ (HL_supp h hl)).trans ?_
  have := n2_HL_le h zero_le_one hh1 l
  rw [one_mul] at this
  have h0 : 0 ≤ B * a ^ 2 * Gg * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h0]

/-- `g𝒟(hv) = (gh^𝒟)𝒟v + (g∂_𝒟h)v` on the components. -/
lemma HL_D1L_HL (b : Bool) (U : Config N n) (κ : Fin 4) (g h : Site n → ℝ) (v : F1) :
    HL g (D1L b U κ (HL h v)) =
      HL (fun z => g z * h (z + sh b κ)) (D1L b U κ v) + HL (fun z => g z * (h (z + sh b κ) - h z)) v := by
  funext μ z
  simp only [Pi.add_apply]
  show ((g z : ℝ) : ℂ) • Dd b U κ (hmul h (v μ)) z = _
  rw [Dd_hmul]
  simp only [HL_apply, hmul, D1L_apply]
  push_cast
  simp only [smul_add, smul_smul]

/-- **(iv), `g𝒟Fλ`**: `‖g𝒟Fλ‖₂ ≤ (a_y + m_ha_y²)B‖g‖_∞𝗊‖λ‖₂ ≤ 2C_hBa_y‖g‖_∞𝗊‖λ‖₂`, the local bounds applied to the
multiplications by `gh^𝒟` and `g∂_𝒟h`. -/
theorem op_iv_DF (G : Module.End ℂ F1) (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ)
    (hh1 : ∀ z, |h z| ≤ 1) (A Dy : Set (Site n)) {m a Ch B q Gg : ℝ} (hm : ∀ z, |h (z + sh b κ) - h z| ≤ m)
    (hma : m * a ≤ Ch) (hCh : 1 ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B) (hq : 0 ≤ q) (hGg : 0 ≤ Gg)
    (g : Site n → ℝ) (hg : IsWt Dy g Gg)
    (hLv : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (G s)) ≤ B * a ^ 2 * Ψ * (q * n2 s))
    (hLd : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (D1L b U κ (G s))) ≤ B * a * Ψ * (q * n2 s))
    (l : F1) (hl : SuppIn A l) :
    n2 (HL g (D1L b U κ (HL h (G (HL h l))))) ≤ 2 * Ch * a * (B * Gg * q * n2 l) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  rw [HL_D1L_HL]
  refine (n2_add _ _).trans ?_
  have w1 := isWt_mul hg (fun z => h (z + sh b κ)) zero_le_one (fun z _ => hh1 _)
  have w2 := isWt_mul hg (fun z => h (z + sh b κ) - h z) hm0 (fun z _ => hm z)
  rw [mul_one] at w1
  have t1 := hLd _ _ w1 _ (HL_supp h hl)
  have t2 := hLv _ _ w2 _ (HL_supp h hl)
  have hn := n2_HL_le h zero_le_one hh1 l
  rw [one_mul] at hn
  have hn0 := n2_nonneg (HL h l)
  have e1 : B * a * Gg * (q * n2 (HL h l)) ≤ a * (B * Gg * q * n2 l) := by
    have : 0 ≤ B * a * Gg * q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hn this]
  have e2 : B * a ^ 2 * (Gg * m) * (q * n2 (HL h l)) ≤ m * a ^ 2 * (B * Gg * q * n2 l) := by
    have : 0 ≤ B * a ^ 2 * Gg * m * q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hn this]
  have hX : 0 ≤ B * Gg * q * n2 l := by have := n2_nonneg l; positivity
  have : a + m * a ^ 2 ≤ 2 * Ch * a := by nlinarith [mul_le_mul_of_nonneg_right hma ha]
  nlinarith [mul_le_mul_of_nonneg_right this hX]

/-- **(iv), `gF𝒟λ`**: `F𝒟λ = hG𝒟(hλ) - hGμ`, the `L²` bound of `G∇^*` and the `L²` bounds of `G` on the restrictions of
`μ` to the at most `N_c` blocks (`‖μ‖₂ ≤ 2m_h‖λ‖₂`): `(1 + 2N_cC_hE_u)Ba_y‖g‖_∞𝗊‖λ‖₂`. -/
theorem op_iv_FD (G : Module.End ℂ F1) (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ)
    (hh1 : ∀ z, |h z| ≤ 1) (A Dy : Set (Site n)) {ι : Type*} (I : Finset ι) (Bk : ι → Set (Site n))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Bk i) (Bk j)) (hnb : ∀ z, z + sh b κ ∈ A → ∃ i ∈ I, z ∈ Bk i)
    {m a Ch B q Gg Nc Eu : ℝ} (hm : ∀ z, |h (z + sh b κ) - h z| ≤ m) (hma : m * a ≤ Ch) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hGg : 0 ≤ Gg) (hNc : (I.card : ℝ) ≤ Nc) (hEu : 0 ≤ Eu)
    (g : Site n → ℝ) (hg : IsWt Dy g Gg)
    (hLs : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (G (D1L b U κ s))) ≤ B * a * Ψ * (q * n2 s))
    (hLb : ∀ i ∈ I, ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn (Bk i) s →
      n2 (HL ψ (G s)) ≤ B * a ^ 2 * Eu * Ψ * (q * n2 s))
    (l : F1) (hl : SuppIn A l) (hT2 : n2 (fun μ => Tsh b U κ (l μ)) ≤ 2 * n2 l) :
    n2 (HL g (HL h (G (HL h (D1L b U κ l))))) ≤ (1 + 2 * Nc * Ch * Eu) * a * (B * Gg * q * n2 l) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hNc0 : (0 : ℝ) ≤ Nc := (Nat.cast_nonneg _).trans hNc
  have hnl := n2_nonneg l
  have hv : G (HL h (D1L b U κ l)) = G (D1L b U κ (HL h l)) - G (muSrc b U κ h l) := by
    rw [D1L_apply, vec_DFD]
    rfl
  rw [HL_mul, hv, map_sub]
  have w1 := isWt_mul hg h zero_le_one (fun z _ => hh1 z)
  rw [mul_one] at w1
  refine (n2_sub _ _).trans ?_
  -- the first term
  have t1 : n2 (HL (fun z => g z * h z) (G (D1L b U κ (HL h l)))) ≤ a * (B * Gg * q * n2 l) := by
    refine (hLs _ _ w1 _ (HL_supp h hl)).trans ?_
    have hn := n2_HL_le h zero_le_one hh1 l
    rw [one_mul] at hn
    have : 0 ≤ B * a * Gg * q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hn this]
  -- the second term
  have hμ : n2 (muSrc b U κ h l) ≤ 2 * m * n2 l := by
    have := n2_HL_le (fun x => h (x + sh b κ) - h x) hm0 hm (fun μ => Tsh b U κ (l μ))
    have e : muSrc b U κ h l = HL (fun x => h (x + sh b κ) - h x) (fun μ => Tsh b U κ (l μ)) := rfl
    rw [e]; nlinarith
  have t2 : n2 (HL (fun z => g z * h z) (G (muSrc b U κ h l))) ≤ 2 * Nc * m * a ^ 2 * Eu * (B * Gg * q * n2 l) := by
    have hK0 : 0 ≤ B * a ^ 2 * Eu * Gg * (q * (2 * m * n2 l)) := by positivity
    have := split_bound I Bk hdisj (fun f : F1 => n2 (HL (fun z => g z * h z) f)) (n2w_p0 _) (n2w_padd _) G
      (muSrc b U κ h l) (muSrc_supp b U κ h hl I Bk hnb) (K := B * a ^ 2 * Eu * Gg * (q * (2 * m * n2 l)))
      (fun i hi => by
        refine (hLb i hi _ _ w1 _ (restr_supp _ _)).trans ?_
        have h1 := (n2_restr_le (Bk i) (muSrc b U κ h l)).trans hμ
        have : 0 ≤ B * a ^ 2 * Eu * Gg * q := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 this])
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right hNc hK0
    nlinarith
  have hX : 0 ≤ B * Gg * q * n2 l := by positivity
  have : 2 * Nc * m * a ^ 2 * Eu * (B * Gg * q * n2 l) ≤ 2 * Nc * Ch * Eu * a * (B * Gg * q * n2 l) := by
    have h0 : 0 ≤ 2 * Nc * Eu * a * (B * Gg * q * n2 l) := by positivity
    have := mul_le_mul_of_nonneg_left hma h0
    nlinarith
  nlinarith

/-- `𝒟'(hw) = h^{𝒟'}𝒟'w + (∂_{𝒟'}h)w` as functions. -/
lemma Dd_hmul_fun (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) (w : Site n → Mat) :
    Dd b U κ (hmul h w) = hmul (fun z => h (z + sh b κ)) (Dd b U κ w) + hmul (fun z => h (z + sh b κ) - h z) w := by
  funext z
  rw [Dd_hmul]
  rfl

/-- **`𝒟𝒟'(hv)` in four terms** (`eq:unit-leibniz` twice), multiplied by `g`. -/
lemma HL_DD_HL (b : Bool) (κ : Fin 4) (b' : Bool) (κ' : Fin 4) (U : Config N n) (g h : Site n → ℝ) (v : F1) :
    HL g (D1L b U κ (D1L b' U κ' (HL h v))) =
      HL (fun z => g z * h (z + sh b κ + sh b' κ')) (D1L b U κ (D1L b' U κ' v)) +
      HL (fun z => g z * (h (z + sh b κ + sh b' κ') - h (z + sh b' κ'))) (D1L b' U κ' v) +
      HL (fun z => g z * (h (z + sh b κ + sh b' κ') - h (z + sh b κ))) (D1L b U κ v) +
      HL (fun z => g z * (h (z + sh b κ + sh b' κ') - h (z + sh b κ) - h (z + sh b' κ') + h z)) v := by
  funext μ z
  simp only [Pi.add_apply, HL_apply, D1L_apply]
  rw [Dd_hmul_fun, Dd_add, Dd_hmul_fun, Dd_hmul_fun]
  simp only [Pi.add_apply, hmul]
  push_cast
  simp only [smul_add, smul_smul]
  have e1 : z + sh b κ + sh b' κ' = z + sh b' κ' + sh b κ := add_right_comm _ _ _
  rw [e1]
  module

set_option maxHeartbeats 1200000 in
-- The triangle inequality expands four differentiated cutoff terms.
/-- **(iv), `g𝒟𝒟'Fλ`**: `(1 + 2m_ha_y + C_h(Ma_j)^{-2}a_y²)B‖g‖_∞𝗊‖λ‖₂ ≤ 4C_hB‖g‖_∞𝗊‖λ‖₂`, the second differences of
`h` taken at the sites of `Δ(y)`. -/
theorem op_iv_DDF (G : Module.End ℂ F1) (b : Bool) (κ : Fin 4) (b' : Bool) (κ' : Fin 4) (U : Config N n)
    (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) (A Dy : Set (Site n)) {m a Ch Mi B q Gg : ℝ}
    (hm : ∀ z, |h (z + sh b κ) - h z| ≤ m) (hm' : ∀ z, |h (z + sh b' κ') - h z| ≤ m)
    (hm2 : ∀ z ∈ Dy, |h (z + sh b κ + sh b' κ') - h (z + sh b κ) - h (z + sh b' κ') + h z| ≤ Ch * Mi)
    (hma : m * a ≤ Ch) (hCh : 1 ≤ Ch) (ha : 0 ≤ a) (hMi : Mi * a ^ 2 ≤ 1) (hMi0 : 0 ≤ Mi) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hGg : 0 ≤ Gg) (g : Site n → ℝ) (hg : IsWt Dy g Gg)
    (hLv : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (G s)) ≤ B * a ^ 2 * Ψ * (q * n2 s))
    (hLd : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (D1L b U κ (G s))) ≤ B * a * Ψ * (q * n2 s))
    (hLd' : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (D1L b' U κ' (G s))) ≤ B * a * Ψ * (q * n2 s))
    (hLdd : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s →
      n2 (HL ψ (D1L b U κ (D1L b' U κ' (G s)))) ≤ B * Ψ * (q * n2 s))
    (l : F1) (hl : SuppIn A l) :
    n2 (HL g (D1L b U κ (D1L b' U κ' (HL h (G (HL h l)))))) ≤ 4 * Ch * (B * Gg * q * n2 l) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hs1 := HL_supp h hl
  have w1 := isWt_mul hg (fun z => h (z + sh b κ + sh b' κ')) zero_le_one (fun z _ => hh1 _)
  have w2 := isWt_mul hg (fun z => h (z + sh b κ + sh b' κ') - h (z + sh b' κ')) hm0 (fun z _ => by
    have := hm (z + sh b' κ'); rwa [add_right_comm] at this)
  have w3 := isWt_mul hg (fun z => h (z + sh b κ + sh b' κ') - h (z + sh b κ)) hm0 (fun z _ => hm' _)
  have w4 := isWt_mul hg (fun z => h (z + sh b κ + sh b' κ') - h (z + sh b κ) - h (z + sh b' κ') + h z)
    (by positivity) hm2
  rw [mul_one] at w1
  have t1 := hLdd _ _ w1 _ hs1
  have t2 := hLd' _ _ w2 _ hs1
  have t3 := hLd _ _ w3 _ hs1
  have t4 := hLv _ _ w4 _ hs1
  have hn := n2_HL_le h zero_le_one hh1 l
  rw [one_mul] at hn
  set Y := n2 (HL h l)
  have hY : 0 ≤ Y := n2_nonneg _
  have hT : n2 (HL g (D1L b U κ (D1L b' U κ' (HL h (G (HL h l)))))) ≤
      (1 + 2 * m * a + Ch * Mi * a ^ 2) * (B * Gg * q * Y) := by
    rw [HL_DD_HL]
    let v := G (HL h l)
    let f₁ := HL (fun z => g z * h (z + sh b κ + sh b' κ')) (D1L b U κ (D1L b' U κ' v))
    let f₂ := HL (fun z => g z * (h (z + sh b κ + sh b' κ') - h (z + sh b' κ'))) (D1L b' U κ' v)
    let f₃ := HL (fun z => g z * (h (z + sh b κ + sh b' κ') - h (z + sh b κ))) (D1L b U κ v)
    let f₄ := HL (fun z => g z * (h (z + sh b κ + sh b' κ') - h (z + sh b κ) - h (z + sh b' κ') + h z)) v
    change n2 (f₁ + f₂ + f₃ + f₄) ≤ _
    have h12 : n2 (f₁ + f₂) ≤ n2 f₁ + n2 f₂ := n2_add f₁ f₂
    have h123 : n2 (f₁ + f₂ + f₃) ≤ n2 f₁ + n2 f₂ + n2 f₃ := by
      exact le_trans (n2_add (f₁ + f₂) f₃) (add_le_add h12 (le_refl (n2 f₃)))
    have h1234 : n2 (f₁ + f₂ + f₃ + f₄) ≤ n2 f₁ + n2 f₂ + n2 f₃ + n2 f₄ := by
      exact le_trans (n2_add (f₁ + f₂ + f₃) f₄) (add_le_add h123 (le_refl (n2 f₄)))
    refine h1234.trans ?_
    have e : (1 + 2 * m * a + Ch * Mi * a ^ 2) * (B * Gg * q * Y) =
        B * Gg * (q * Y) + B * a * (Gg * m) * (q * Y) + B * a * (Gg * m) * (q * Y) +
          B * a ^ 2 * (Gg * (Ch * Mi)) * (q * Y) := by ring
    rw [e]
    exact add_le_add (add_le_add (add_le_add t1 t2) t3) t4
  refine hT.trans ?_
  have hX : 0 ≤ B * Gg * q := by positivity
  have hCh0 : 0 ≤ Ch := zero_le_one.trans hCh
  have hk : 1 + 2 * m * a + Ch * Mi * a ^ 2 ≤ 4 * Ch := by
    have h := mul_le_mul_of_nonneg_left hMi hCh0
    nlinarith only [h, hCh, hma]
  have hk0 : 0 ≤ 1 + 2 * m * a + Ch * Mi * a ^ 2 := by positivity
  calc (1 + 2 * m * a + Ch * Mi * a ^ 2) * (B * Gg * q * Y) ≤ (1 + 2 * m * a + Ch * Mi * a ^ 2) * (B * Gg * q * n2 l) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hX) hk0
    _ ≤ 4 * Ch * (B * Gg * q * n2 l) := mul_le_mul_of_nonneg_right hk (by have := n2_nonneg l; positivity)

/-- **(iv), `g𝒟F𝒟'λ`**: `v = G(h𝒟'λ) = v₁ - v₂`, `v₁ = G𝒟'(hλ)`, `v₂ = Gμ'`; the `L²` bounds of `∇G∇^*`, `G∇^*`,
`∇G`, `G` give `‖ψ𝒟v‖₂ ≤ (1 + 2N_cC_hE_u)BΨ𝗊‖λ‖₂`, `‖ψv‖₂ ≤ (1 + 2N_cC_hE_u)Ba_yΨ𝗊‖λ‖₂`, and
`g𝒟F𝒟'λ = gh^𝒟𝒟v + g(∂_𝒟h)v` the bound `(1 + C_h)(1 + 2N_cC_hE_u)B‖g‖_∞𝗊‖λ‖₂ ≤ 6N_cC_h²E_uB‖g‖_∞𝗊‖λ‖₂`. -/
theorem op_iv_DFD (G : Module.End ℂ F1) (b : Bool) (κ : Fin 4) (b' : Bool) (κ' : Fin 4) (U : Config N n)
    (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) (A Dy : Set (Site n)) {ι : Type*} (I : Finset ι)
    (Bk : ι → Set (Site n)) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Bk i) (Bk j))
    (hnb : ∀ z, z + sh b' κ' ∈ A → ∃ i ∈ I, z ∈ Bk i)
    {m a Ch B q Gg Nc Eu : ℝ} (hm : ∀ z, |h (z + sh b κ) - h z| ≤ m) (hm' : ∀ z, |h (z + sh b' κ') - h z| ≤ m)
    (hma : m * a ≤ Ch) (hCh : 1 ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B) (hq : 0 ≤ q) (hGg : 0 ≤ Gg)
    (hNc : (I.card : ℝ) ≤ Nc) (hNc1 : 1 ≤ Nc) (hEu : 1 ≤ Eu) (g : Site n → ℝ) (hg : IsWt Dy g Gg)
    (hLDs : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s →
      n2 (HL ψ (D1L b U κ (G (D1L b' U κ' s)))) ≤ B * Ψ * (q * n2 s))
    (hLs : ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn A s → n2 (HL ψ (G (D1L b' U κ' s))) ≤ B * a * Ψ * (q * n2 s))
    (hLbd : ∀ i ∈ I, ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn (Bk i) s →
      n2 (HL ψ (D1L b U κ (G s))) ≤ B * a * Eu * Ψ * (q * n2 s))
    (hLb : ∀ i ∈ I, ∀ ψ Ψ, IsWt Dy ψ Ψ → ∀ s, SuppIn (Bk i) s →
      n2 (HL ψ (G s)) ≤ B * a ^ 2 * Eu * Ψ * (q * n2 s))
    (l : F1) (hl : SuppIn A l) (hT2 : n2 (fun μ => Tsh b' U κ' (l μ)) ≤ 2 * n2 l) :
    n2 (HL g (D1L b U κ (HL h (G (HL h (D1L b' U κ' l)))))) ≤ 6 * Nc * Ch ^ 2 * Eu * (B * Gg * q * n2 l) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hNc0 : (0 : ℝ) ≤ Nc := by linarith
  have hnl := n2_nonneg l
  have hn := n2_HL_le h zero_le_one hh1 l
  rw [one_mul] at hn
  have hμ : n2 (muSrc b' U κ' h l) ≤ 2 * m * n2 l := by
    have := n2_HL_le (fun x => h (x + sh b' κ') - h x) hm0 hm' (fun μ => Tsh b' U κ' (l μ))
    have e : muSrc b' U κ' h l = HL (fun x => h (x + sh b' κ') - h x) (fun μ => Tsh b' U κ' (l μ)) := rfl
    rw [e]; nlinarith
  have hv : G (HL h (D1L b' U κ' l)) = G (D1L b' U κ' (HL h l)) - G (muSrc b' U κ' h l) := by
    rw [D1L_apply, vec_DFD]; rfl
  -- a weight `ψ` with `|ψ| ≤ Ψ` supported in `Δ(y)`
  have bD : ∀ ψ Ψ, IsWt Dy ψ Ψ → 0 ≤ Ψ →
      n2 (HL ψ (D1L b U κ (G (HL h (D1L b' U κ' l))))) ≤ (1 + 2 * Nc * Ch * Eu) * (B * Ψ * q * n2 l) := by
    intro ψ Ψ hψ hΨ
    rw [hv, map_sub, map_sub]
    refine (n2_sub _ _).trans ?_
    have a1 : n2 (HL ψ (D1L b U κ (G (D1L b' U κ' (HL h l))))) ≤ B * Ψ * q * n2 l := by
      refine (hLDs _ _ hψ _ (HL_supp h hl)).trans ?_
      have : 0 ≤ B * Ψ * q := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hn this]
    have a2 : n2 (HL ψ (D1L b U κ (G (muSrc b' U κ' h l)))) ≤ 2 * Nc * Ch * Eu * (B * Ψ * q * n2 l) := by
      have hK0 : 0 ≤ B * a * Eu * Ψ * (q * (2 * m * n2 l)) := by positivity
      have := split_bound I Bk hdisj (fun f : F1 => n2 (HL ψ (D1L b U κ f))) (by simp [n2_zero])
        (fun f g => by simp only [map_add]; exact n2_add _ _) G (muSrc b' U κ' h l)
        (muSrc_supp b' U κ' h hl I Bk hnb) (K := B * a * Eu * Ψ * (q * (2 * m * n2 l)))
        (fun i hi => by
          refine (hLbd i hi _ _ hψ _ (restr_supp _ _)).trans ?_
          have h1 := (n2_restr_le (Bk i) (muSrc b' U κ' h l)).trans hμ
          have : 0 ≤ B * a * Eu * Ψ * q := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 this])
      refine this.trans ?_
      have h2 := mul_le_mul_of_nonneg_right hNc hK0
      have h3 : Nc * (B * a * Eu * Ψ * (q * (2 * m * n2 l))) ≤ 2 * Nc * Ch * Eu * (B * Ψ * q * n2 l) := by
        have h0 : 0 ≤ 2 * Nc * Eu * (B * Ψ * q * n2 l) := by positivity
        have := mul_le_mul_of_nonneg_left (show a * m ≤ Ch by linarith) h0
        nlinarith
      linarith
    linarith
  have bV : ∀ ψ Ψ, IsWt Dy ψ Ψ → 0 ≤ Ψ →
      n2 (HL ψ (G (HL h (D1L b' U κ' l)))) ≤ (1 + 2 * Nc * Ch * Eu) * a * (B * Ψ * q * n2 l) := by
    intro ψ Ψ hψ hΨ
    rw [hv, map_sub]
    refine (n2_sub _ _).trans ?_
    have a1 : n2 (HL ψ (G (D1L b' U κ' (HL h l)))) ≤ a * (B * Ψ * q * n2 l) := by
      refine (hLs _ _ hψ _ (HL_supp h hl)).trans ?_
      have : 0 ≤ B * a * Ψ * q := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hn this]
    have a2 : n2 (HL ψ (G (muSrc b' U κ' h l))) ≤ 2 * Nc * Ch * Eu * a * (B * Ψ * q * n2 l) := by
      have hK0 : 0 ≤ B * a ^ 2 * Eu * Ψ * (q * (2 * m * n2 l)) := by positivity
      have := split_bound I Bk hdisj (fun f : F1 => n2 (HL ψ f)) (n2w_p0 _) (n2w_padd _) G (muSrc b' U κ' h l)
        (muSrc_supp b' U κ' h hl I Bk hnb) (K := B * a ^ 2 * Eu * Ψ * (q * (2 * m * n2 l)))
        (fun i hi => by
          refine (hLb i hi _ _ hψ _ (restr_supp _ _)).trans ?_
          have h1 := (n2_restr_le (Bk i) (muSrc b' U κ' h l)).trans hμ
          have : 0 ≤ B * a ^ 2 * Eu * Ψ * q := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 this])
      refine this.trans ?_
      have h2 := mul_le_mul_of_nonneg_right hNc hK0
      have h3 : Nc * (B * a ^ 2 * Eu * Ψ * (q * (2 * m * n2 l))) ≤ 2 * Nc * Ch * Eu * a * (B * Ψ * q * n2 l) := by
        have h0 : 0 ≤ 2 * Nc * Eu * a * (B * Ψ * q * n2 l) := by positivity
        have := mul_le_mul_of_nonneg_left (show a * m ≤ Ch by linarith) h0
        nlinarith
      linarith
    linarith
  rw [HL_D1L_HL]
  refine (n2_add _ _).trans ?_
  have w1 := isWt_mul hg (fun z => h (z + sh b κ)) zero_le_one (fun z _ => hh1 _)
  have w2 := isWt_mul hg (fun z => h (z + sh b κ) - h z) hm0 (fun z _ => hm z)
  rw [mul_one] at w1
  have t1 := bD _ _ w1 hGg
  have t2 := bV _ _ w2 (mul_nonneg hGg hm0)
  have hX : 0 ≤ B * Gg * q * n2 l := by positivity
  have hP : 0 ≤ 1 + 2 * Nc * Ch * Eu := by positivity
  have e2 : (1 + 2 * Nc * Ch * Eu) * a * (B * (Gg * m) * q * n2 l) =
      (1 + 2 * Nc * Ch * Eu) * (m * a) * (B * Gg * q * n2 l) := by ring
  have e3 : (1 + 2 * Nc * Ch * Eu) * (m * a) * (B * Gg * q * n2 l) ≤ (1 + 2 * Nc * Ch * Eu) * Ch * (B * Gg * q * n2 l) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hma hP) hX
  have hk : (1 + 2 * Nc * Ch * Eu) * (1 + Ch) ≤ 6 * Nc * Ch ^ 2 * Eu := by
    have h1 : 1 ≤ Nc * Ch * Eu := by
      have : 1 ≤ Nc * Ch := one_le_mul_of_one_le_of_one_le hNc1 hCh
      exact one_le_mul_of_one_le_of_one_le this hEu
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hk hX]

/-- **(iv), `gF𝒟𝒟'λ`, by transposition**: `‖w‖₂² ≤ Re P(φ, F𝒟𝒟'λ) = Re P(𝒟'^T𝒟^TFφ, λ)` with `φ` supported in `Δ(y)`,
`‖φ‖₂ ≤ ‖g‖_∞‖w‖₂` (the symmetry of `F` and the adjoints `𝒟^T` of the differences for the pairing `P`), the block
Cauchy–Schwarz inequality, and `op_iv_DDF` with `y` and `y'` exchanged (the weight `1_{Δ(y')}`): `4C_hB‖g‖_∞𝗊‖λ‖₂`. -/
theorem op_iv_FDD (G : Module.End ℂ F1) (b : Bool) (κ : Fin 4) (b' : Bool) (κ' : Fin 4) (U : Config N n)
    (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) (A Dy : Set (Site n)) {m a Ch Mi B q Gg : ℝ}
    (P : F1 → F1 → ℂ)
    (hPF : ∀ u w, P u (HL h (G (HL h w))) = P (HL h (G (HL h u))) w)
    (hPD : ∀ (c : Bool) (ρ : Fin 4) u w, P u (D1L c U ρ w) = P (D1L (!c) U ρ u) w)
    (hCS : ∀ u w, SuppIn A w → (P u w).re ≤ n2 (HL (A.indicator 1) u) * n2 w)
    (g : Site n → ℝ) (hg : IsWt Dy g Gg)
    (hrep : ∀ f : F1, ∃ φ, SuppIn Dy φ ∧ n2 φ ≤ Gg * n2 (HL g f) ∧ n2 (HL g f) ^ 2 ≤ (P φ f).re)
    (hm : ∀ z, |h (z + sh (!b') κ') - h z| ≤ m) (hm' : ∀ z, |h (z + sh (!b) κ) - h z| ≤ m)
    (hm2 : ∀ z ∈ A, |h (z + sh (!b') κ' + sh (!b) κ) - h (z + sh (!b') κ') - h (z + sh (!b) κ) + h z| ≤ Ch * Mi)
    (hma : m * a ≤ Ch) (hCh : 1 ≤ Ch) (ha : 0 ≤ a) (hMi : Mi * a ^ 2 ≤ 1) (hMi0 : 0 ≤ Mi) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hGg : 0 ≤ Gg)
    (hLv : ∀ ψ Ψ, IsWt A ψ Ψ → ∀ s, SuppIn Dy s → n2 (HL ψ (G s)) ≤ B * a ^ 2 * Ψ * (q * n2 s))
    (hLd : ∀ ψ Ψ, IsWt A ψ Ψ → ∀ s, SuppIn Dy s →
      n2 (HL ψ (D1L (!b') U κ' (G s))) ≤ B * a * Ψ * (q * n2 s))
    (hLd' : ∀ ψ Ψ, IsWt A ψ Ψ → ∀ s, SuppIn Dy s →
      n2 (HL ψ (D1L (!b) U κ (G s))) ≤ B * a * Ψ * (q * n2 s))
    (hLdd : ∀ ψ Ψ, IsWt A ψ Ψ → ∀ s, SuppIn Dy s →
      n2 (HL ψ (D1L (!b') U κ' (D1L (!b) U κ (G s)))) ≤ B * Ψ * (q * n2 s))
    (l : F1) (hl : SuppIn A l) :
    n2 (HL g (HL h (G (HL h (D1L b U κ (D1L b' U κ' l)))))) ≤ 4 * Ch * (B * Gg * q * n2 l) := by
  classical
  set x := n2 (HL g (HL h (G (HL h (D1L b U κ (D1L b' U κ' l)))))) with hx
  obtain ⟨φ, hφs, hφn, hφr⟩ := hrep (HL h (G (HL h (D1L b U κ (D1L b' U κ' l)))))
  rw [← hx] at hφn hφr
  have hwt : IsWt A (A.indicator 1) 1 := by
    refine ⟨fun z hz => Set.indicator_of_notMem hz _, fun z => ?_⟩
    by_cases hz : z ∈ A
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  -- the transposition
  have eP : P φ (HL h (G (HL h (D1L b U κ (D1L b' U κ' l))))) =
      P (D1L (!b') U κ' (D1L (!b) U κ (HL h (G (HL h φ))))) l := by
    rw [hPF, hPD, hPD]
  have hdd := op_iv_DDF G (!b') κ' (!b) κ U h hh1 Dy A hm hm' hm2 hma hCh ha hMi hMi0 hB hq zero_le_one
    (A.indicator 1) hwt hLv hLd hLd' hLdd φ hφs
  have hcs := hCS (D1L (!b') U κ' (D1L (!b) U κ (HL h (G (HL h φ))))) l hl
  rw [← eP] at hcs
  have hnl := n2_nonneg l
  have hx0 : 0 ≤ x := n2_nonneg _
  have h1 : x ^ 2 ≤ 4 * Ch * (B * 1 * q * n2 φ) * n2 l := by
    refine hφr.trans (hcs.trans ?_)
    exact mul_le_mul_of_nonneg_right hdd hnl
  have h2 : 4 * Ch * (B * 1 * q * n2 φ) * n2 l ≤ 4 * Ch * (B * q * (Gg * x)) * n2 l := by
    have : 0 ≤ 4 * Ch * B * q * n2 l := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hφn this]
  have h3 : x * x ≤ (4 * Ch * (B * Gg * q * n2 l)) * x := by nlinarith
  by_contra hc
  push_neg at hc
  have hK : 0 ≤ 4 * Ch * (B * Gg * q * n2 l) := by positivity
  have hxpos : 0 < x := lt_of_le_of_lt hK hc
  nlinarith

end VecUnits
end WalkLocal
end CoreLean

end
