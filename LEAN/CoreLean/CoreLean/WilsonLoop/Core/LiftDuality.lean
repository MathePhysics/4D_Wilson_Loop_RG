module

public import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.LAGridExtend
import CoreLean.WilsonLoop.Core.ChangeOfBaseCoarseMove
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.LiftNearSite
import CoreLean.WilsonLoop.Core.SiteBoxOscillation
import CoreLean.WilsonLoop.Core.TorusMeanDivergence
import CoreLean.WilsonLoop.Core.TwoRunFlatGauge

/-!
# The block average against the transposed lift, by duality

For a bounded form `s` without any regularity, the block average `Q'(U)s_μ` and the transposed lift
`(𝓛ᵀs)_μ` are not close at a single site.  Their difference is small when it is paired with a
function `v` of the coarse sites whose differences are small (Supplement `lem:two-run-vertex`,
"Comparison by duality").

## Main statements

* `MultiscaleAverages.exists_flow_of_isUnitStencil`: the difference of two unit stencils is the
  divergence of a bounded flow of finite range.
* `MultiscaleAverages.norm_Ad_inv_transport_sub_le`: the transports from two neighbouring coarse
  sites to a fine site differ by the averaged link up to the curvature.
* `MultiscaleAverages.exists_norm_sum_QpStep_sub_straightLiftT_le`: the comparison.

## Implementation notes

* **The gauges.**  Each coarse site `y` of the support of `v` has its own axial gauge `u_y`, and
  only the transports `u_y(Ly)⁻¹ u_y(b)` enter.  The two gauges of neighbouring sites are compared
  on a ball in which both are near `1` (`norm_inv_mul_sub_inv_mul_le`).
* **The curvature is bounded near the support of `v` only.**  If `v` vanishes at one of two
  neighbouring sites, the gauge of the other site is used for both.

## References

Supplement `lem:two-run-vertex`, `lem:two-lattice-products`, `lem:form-lift`(iv).
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open LatticePaths LatticeKappa Blocks BlockHolonomies RegularAverages RelativeAverage BlockPaths
  WilsonLoop SequenceOperators ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

/-! ### The flow and the transports -/

/-- **The difference of two unit stencils is the divergence of a flow** (Supplement
`lem:two-lattice-products`, the two means): the rows of two unit stencils at a fine site have the
same mass and lie within three coarse steps of its block. -/
theorem exists_flow_of_isUnitStencil {h m k j : ℕ}
    {w w' : Fin 4 → Site (nn h m k j) → Site (nn h m k (j + 1)) → ℝ} (hw : IsUnitStencil w)
    (hw' : IsUnitStencil w') (hj : j < k) (μ : Fin 4) :
    ∃ a : Site (nn h m k j) → Fin 4 → Site (nn h m k (j + 1)) → ℝ,
      (∀ b ρ y, |a b ρ y| ≤ 4 * ((2 * h + 1 : ℕ) : ℝ)) ∧
      (∀ b ρ y, a b ρ y ≠ 0 → dinf b (up h m k j y) ≤ 4 * (2 * h + 1)) ∧
      ∀ b y, w μ b y - w' μ b y = ∑ ρ, (a b ρ (y - unit _ ρ) - a b ρ y) := by
  have near {b : Site (nn h m k j)} {y : Site (nn h m k (j + 1))}
      (hy : dinf b (up h m k j y) ≤ 3 * (2 * h + 1)) : dinf y (blockIndex hj b) ≤ 3 := by
    have e := dinf_triangle (up h m k j y) b (up h m k j (blockIndex hj b))
    rw [dinf_comm _ b, dinf_up_up hj] at e
    have := dinf_up_blockIndex_le hj b
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left (a := 2 * h + 1) (by omega))
  have row (b : Site (nn h m k j)) := exists_torus_divergence_of_sum_eq (blockIndex hj b) 3
    (w μ b) (w' μ b) (fun y hy ↦ near (hy.elim (hw.range μ b y) (hw'.range μ b y)))
    (by rw [hw.mass, hw'.mass])
  choose a ha hs hdiv using row
  refine ⟨a, fun b ρ y ↦ (ha b ρ y).trans ?_, fun b ρ y hy ↦ ?_, hdiv⟩
  · linarith [hw.variation μ b, hw'.variation μ b]
  · have e := dinf_triangle b (up h m k j (blockIndex hj b)) (up h m k j y)
    rw [dinf_up_up hj, dinf_comm (blockIndex hj b)] at e
    have := dinf_up_blockIndex_le hj b
    have := Nat.mul_le_mul_left (2 * h + 1) (hs b ρ y hy)
    omega

/-- **The transports of two gauges in which the links of a ball are near `1`**: from the centre `p`
to a site of the ball they differ by at most `8 R ε`. -/
theorem norm_inv_mul_sub_inv_mul_le {n : ℕ} [NeZero n] {U : Config N n} {u u' : Site n → GLN}
    (hU : U.IsGaugeField) (hu : ∀ z, IsU (u z)) (hu' : ∀ z, IsU (u' z)) {p b : Site n} {R : ℕ}
    {ε : ℝ} (hb : ∀ c ∈ bondsIn (siteBox p R), ‖(U.gauge u c.1 c.2 : Mat) - 1‖ ≤ ε)
    (hb' : ∀ c ∈ bondsIn (siteBox p R), ‖(U.gauge u' c.1 c.2 : Mat) - 1‖ ≤ ε)
    (hp : b ∈ siteBox p R) :
    ‖(((u' p)⁻¹ * u' b : GLN) : Mat) - ((u p)⁻¹ * u b : GLN)‖ ≤ 4 * R * (2 * ε) := by
  -- the quotient of the two gauges changes little along a bond
  let f : Site n → Mat := fun z ↦ ((u' z * (u z)⁻¹ : GLN) : Mat)
  have hf := norm_sub_le_of_mem_siteBox (f := f) (δ := 2 * ε) (fun c hc ↦ ?_) hp
  · have e : (((u' p)⁻¹ * u' b : GLN) : Mat) - ((u p)⁻¹ * u b : GLN) =
        ((u' p)⁻¹ : GLN) * (f b - f p) * u b := by
      simp only [f, mul_sub, sub_mul, ← Units.val_mul]
      congr 2 <;> group
    rw [e, CStarRing.norm_mul_mem_unitary _ (hu b), CStarRing.norm_mem_unitary_mul _ (hu' p).inv]
    exact hf
  · obtain ⟨κ, z⟩ := c
    have hV (v : Site n → GLN) (hv : ∀ z, IsU (v z)) : IsU (U.gauge v κ z) :=
      ((hv z).mul (hU κ z)).mul (hv _).inv
    have e : f z = (U.gauge u' κ z : Mat) * f (z + unit n κ) * ((U.gauge u κ z)⁻¹ : GLN) := by
      simp only [f, Config.gauge, ← Units.val_mul]
      congr 1
      group
    have hfu : f (z + unit n κ) ∈ Matrix.unitaryGroup (Fin N) ℂ := (hu' _).mul (hu _).inv
    have e' : f (z + unit n κ) - f z =
        (f (z + unit n κ) * ((U.gauge u κ z : Mat) - 1) -
          ((U.gauge u' κ z : Mat) - 1) * f (z + unit n κ)) * ((U.gauge u κ z)⁻¹ : GLN) := by
      rw [e]
      simp only [sub_mul, mul_sub, mul_assoc, Units.mul_inv, mul_one, one_mul]
      abel
    rw [e', CStarRing.norm_mul_mem_unitary _ (hV u hu).inv]
    refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ hfu, CStarRing.norm_mul_mem_unitary _ hfu, two_mul]
    exact add_le_add (hb (κ, z) hc) (hb' (κ, z) hc)

/-- The adjoint actions of the inverses of two unitary matrices. -/
theorem norm_Ad_inv_sub_Ad_inv_le {W W' : GLN} (hW : IsU W) (hW' : IsU W') (Z : Mat) :
    ‖Ad W⁻¹ Z - Ad W'⁻¹ Z‖ ≤ 2 * ‖(W : Mat) - W'‖ * ‖Z‖ := by
  have e : ‖((W⁻¹ : GLN) : Mat) - (W'⁻¹ : GLN)‖ = ‖(W : Mat) - W'‖ := by
    rw [inv_val_eq_star hW, inv_val_eq_star hW', ← star_sub, norm_star]
  exact (norm_Ad_sub_Ad_le hW.inv hW'.inv Z).trans_eq (by rw [e])

/-- **The transports of two neighbouring coarse sites** (Supplement `lem:two-run-vertex`,
"Comparison by duality": closing the paths costs the curvature): let `u` and `u'` be gauges in which
the links within `6L` of the centres of `y` and of `y + e_ρ` are within `ε` of `1`, each needed only
if the value at this site does not vanish.  Then the values `v` and `v'` at the two sites,
transported to a fine site `b` within `4L` of `Ly`, differ by the covariant difference with the
averaged link, up to `C ε (|v| + |v'|)`. -/
theorem norm_Ad_inv_transport_sub_le [NeZero N] {G : GaugeGroup N} {h m k j : ℕ} (hj : j < k)
    (hn : 4 * h + 2 ≤ nn h m k j) {U : Config N (nn h m k j)} (hU : IsGField G U)
    {u u' : Site (nn h m k j) → GLN} (hu : ∀ z, u z ∈ G.carrier) (hu' : ∀ z, u' z ∈ G.carrier)
    {y : Site (nn h m k (j + 1))} {ρ : Fin 4} {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : 1024 * ((2 * h + 1 : ℕ) : ℝ) * ε ≤ 1) {v v' : Mat}
    (hb : v ≠ 0 → ∀ c ∈ bondsIn (siteBox (up h m k j y) (6 * (2 * h + 1))),
      ‖(U.gauge u c.1 c.2 : Mat) - 1‖ ≤ ε)
    (hb' : v' ≠ 0 → ∀ c ∈ bondsIn (siteBox (up h m k j (y + unit _ ρ)) (6 * (2 * h + 1))),
      ‖(U.gauge u' c.1 c.2 : Mat) - 1‖ ≤ ε)
    {b : Site (nn h m k j)} (hby : dinf b (up h m k j y) ≤ 4 * (2 * h + 1)) :
    ‖Ad ((u' (up h m k j (y + unit _ ρ)))⁻¹ * u' b)⁻¹ v' - Ad ((u (up h m k j y))⁻¹ * u b)⁻¹ v‖ ≤
      ‖Ad (avgM U (up h m k j y) ρ h) v' - v‖ +
        240 * ((2 * h + 1 : ℕ) : ℝ) * ε * (‖v‖ + ‖v'‖) := by
  set p := up h m k j y
  set p' := up h m k j (y + unit _ ρ) with hp'
  have hpp : dinf p p' ≤ 2 * h + 1 := (dinf_up_le hj _ _).trans
    (mul_le_of_le_one_right (by omega) (by rw [dinf_comm]; exact dinf_add_unit y ρ))
  have hpp' : dinf p' p ≤ 2 * h + 1 := dinf_comm p p' ▸ hpp
  have hc : cPlus p ρ h = p' := cPlus_up hj y ρ
  -- the statement with one gauge `t` for both sites
  have key {t : Site (nn h m k j) → GLN} {q : Site (nn h m k j)} (ht : ∀ z, t z ∈ G.carrier)
      (hq : dinf p q ≤ 2 * h + 1) (hq' : dinf p' q ≤ 2 * h + 1)
      (hbt : ∀ c ∈ bondsIn (siteBox q (6 * (2 * h + 1))),
        ‖(U.gauge t c.1 c.2 : Mat) - 1‖ ≤ ε) :
      ‖Ad ((u' p')⁻¹ * u' b)⁻¹ v' - Ad ((u p)⁻¹ * u b)⁻¹ v‖ ≤
        ‖Ad (avgM U p ρ h) v' - v‖ + 240 * ((2 * h + 1 : ℕ) : ℝ) * ε * (‖v‖ + ‖v'‖) := by
    -- the change of the gauge at one of the sites
    have change {r : Site (nn h m k j) → GLN} {o : Site (nn h m k j)} {Z : Mat}
        (hr : ∀ z, r z ∈ G.carrier) (ho : dinf o q ≤ 2 * h + 1) (hbo : dinf b o ≤ 5 * (2 * h + 1))
        (hbr : Z ≠ 0 → ∀ c ∈ bondsIn (siteBox o (6 * (2 * h + 1))),
          ‖(U.gauge r c.1 c.2 : Mat) - 1‖ ≤ ε) :
        ‖Ad ((r o)⁻¹ * r b)⁻¹ Z - Ad ((t o)⁻¹ * t b)⁻¹ Z‖ ≤
          80 * ((2 * h + 1 : ℕ) : ℝ) * ε * ‖Z‖ := by
      rcases eq_or_ne Z 0 with rfl | hZ
      · simp [Ad]
      have hir (z) : IsU (r z) := G.unitary _ (hr z)
      have hit (z) : IsU (t z) := G.unitary _ (ht z)
      have hsub : siteBox o (5 * (2 * h + 1)) ⊆ siteBox q (6 * (2 * h + 1)) := fun z hz ↦
        mem_siteBox.2 ((dinf_triangle z o q).trans
          ((add_le_add (mem_siteBox.1 hz) ho).trans (by omega)))
      have hsub' : siteBox o (5 * (2 * h + 1)) ⊆ siteBox o (6 * (2 * h + 1)) :=
        siteBox_mono _ (by omega)
      have h₁ := norm_inv_mul_sub_inv_mul_le hU.gauge hit hir (R := 5 * (2 * h + 1))
        (fun c hc ↦ hbt c (mem_bondsIn.2 ((mem_bondsIn.1 hc).imp (hsub ·) (hsub ·))))
        (fun c hc ↦ hbr hZ c (mem_bondsIn.2 ((mem_bondsIn.1 hc).imp (hsub' ·) (hsub' ·))))
        (mem_siteBox.2 hbo)
      refine (norm_Ad_inv_sub_Ad_inv_le ((hir _).inv.mul (hir _)) ((hit _).inv.mul (hit _)) Z).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ zero_le_two)
          (norm_nonneg _)).trans_eq ?_)
      push_cast
      ring
    have h₁ := change hu hq (hby.trans (by omega)) hb
    have h₂ := change hu' hq' ((dinf_triangle b p p').trans (by omega)) hb'
    -- the averaged link in the gauge `t`
    have hreg {z o} (ho : dinf o q ≤ 2 * h + 1) (hz : z ∈ RegB o h) :
        z ∈ (siteBox q (6 * (2 * h + 1)) : Set _) := by
      obtain ⟨w, hw, rfl⟩ := hz
      exact mem_siteBox.2 ((dinf_triangle _ o _).trans ((add_le_add
        (GridMaps.dinf_ofs_self_le o (B := h) fun i ↦ abs_le.2 (hw i)) ho).trans (by omega)))
    have hM := norm_gauge_avgM_sub_one_le (κ := ρ) hn hε hε₁ hU ht hbt (fun z hz ↦ hreg hq hz)
      (fun z hz ↦ hreg hq' (hc ▸ hz))
    rw [hc] at hM
    set Q : GLN := t p * avgM U p ρ h * (t p')⁻¹ with hQ
    have hQ₁ : 40 * (RetainedUnit.Lr h * ε) ≤ 1 / 2 := by
      rw [RetainedUnit.Lr]
      linarith
    have h₃ : ‖Ad ((t p')⁻¹ * t b)⁻¹ v' - Ad ((t p)⁻¹ * t b)⁻¹ v‖ ≤
        ‖Ad (avgM U p ρ h) v' - v‖ + 160 * ((2 * h + 1 : ℕ) : ℝ) * ε * ‖v'‖ := by
      have e₁ : ‖Ad ((t p')⁻¹ * t b)⁻¹ v' - Ad ((t p)⁻¹ * t b)⁻¹ v‖ =
          ‖Ad (t p') v' - Ad (t p) v‖ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, Ad_mul, Ad_mul, ← Ad_sub,
          SupportCont.opNorm_Ad_unitary (IsU.inv (G.unitary _ (ht b)))]
      have e₂ : Ad Q (Ad (t p') v') - Ad (t p) v = Ad (t p) (Ad (avgM U p ρ h) v' - v) := by
        rw [Ad_sub, ← Ad_mul, ← Ad_mul, hQ, inv_mul_cancel_right]
      have h₄ := norm_Ad_sub_le_of_norm_sub_one_le Q (Ad (t p') v') hM hQ₁
      rw [G.opNorm_Ad (ht p'), norm_sub_rev] at h₄
      rw [e₁, ← G.opNorm_Ad (ht p) (Ad (avgM U p ρ h) v' - v), ← e₂, add_comm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad Q (Ad (t p') v')) _).trans
        (add_le_add (h₄.trans_eq ?_) le_rfl)
      rw [RetainedUnit.Lr]
      ring
    have h₅ := norm_sub_le_norm_sub_add_norm_sub (Ad ((u' p')⁻¹ * u' b)⁻¹ v')
      (Ad ((t p')⁻¹ * t b)⁻¹ v') (Ad ((u p)⁻¹ * u b)⁻¹ v)
    have h₆ := norm_sub_le_norm_sub_add_norm_sub (Ad ((t p')⁻¹ * t b)⁻¹ v')
      (Ad ((t p)⁻¹ * t b)⁻¹ v) (Ad ((u p)⁻¹ * u b)⁻¹ v)
    rw [norm_sub_rev (Ad ((t p)⁻¹ * t b)⁻¹ v)] at h₆
    have : 0 ≤ 160 * ((2 * h + 1 : ℕ) : ℝ) * ε * ‖v‖ := by positivity
    linarith
  rcases eq_or_ne v 0 with hv | hv
  · rcases eq_or_ne v' 0 with hv' | hv'
    · simp [hv, hv', Ad]
    · exact key hu' hpp (by simp) (hb' hv')
  · exact key hu (by simp) hpp' (hb hv)

/-- The column of a family of real numbers bounded by `D` which vanish outside the ball of radius
`4L` about `Ly`. -/
private theorem sum_abs_le_of_support {h m k j : ℕ} {f : Site (nn h m k j) → ℝ} {D : ℝ}
    {y : Site (nn h m k (j + 1))} (hf : ∀ b, |f b| ≤ D)
    (hs : ∀ b, f b ≠ 0 → dinf b (up h m k j y) ≤ 4 * (2 * h + 1)) :
    ∑ b, |f b| ≤ (9 * ((2 * h + 1 : ℕ) : ℝ)) ^ 4 * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hf 0)
  let cells := Cubes.enlargeIter (4 * (2 * h + 1)) {up h m k j y}
  have hcard : (#cells : ℝ) ≤ (9 * ((2 * h + 1 : ℕ) : ℝ)) ^ 4 := by
    have : #cells ≤ (9 * (2 * h + 1)) ^ 4 := by
      refine (Cubes.card_enlargeIter_le_two_mul_add_one _ _).trans ?_
      rw [card_singleton, mul_one]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast this
  refine (Real.le_norm_self _).trans (norm_sum_le_of_support_subset hcard hD
    (fun b _ ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hf b) fun b _ hb ↦ ?_)
  by_contra hne
  exact hb (Cubes.mem_enlargeIter.2 ⟨_, mem_singleton_self _,
    Cubes.near_iff'.2 (dinf_le_iff.1 (hs b fun h0 ↦ hne (by rw [h0, abs_zero])))⟩)

/-- **The block average and the transposed lift are means of transported values** (Supplement
`lem:two-run-vertex`, "Comparison by duality"): in a gauge `u` in which the links near `Ly` are
within `ε` of `1`, the difference `Q'(U)s_μ - (𝓛ᵀs)_μ` at `y` is the difference of the two unit
stencils applied to the values transported by `u(Ly)⁻¹ u(b)`, up to `C ε sup |s|`. -/
theorem exists_norm_QpStep_sub_straightLiftT_sub_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ d > 0, ∃ C, 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} {u : Site (nn h m k j) → GLN} {y : Site (nn h m k (j + 1))}
        {ε M : ℝ}, 0 ≤ ε → ε ≤ d → IsGField G U → (∀ z, u z ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε) →
      ∀ {s : Form1 N (nn h m k j)},
      (∀ κ, ∀ z ∈ siteBox (up h m k j y) (5 * (2 * h + 1)), ‖s κ z‖ ≤ M) → ∀ μ,
      ‖QpStep h m k j U (s μ) y - straightLiftT U hj ⊤ s μ y -
          (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ • ∑ b, ((if blockIndex hj b = y then 1 else 0) -
            straightLiftWeight hj μ b y) • Ad ((u (up h m k j y))⁻¹ * u b) (s μ b)‖ ≤
        C * ε * M := by
  obtain ⟨d₁, hd₁, C₁, hC₁, H₁⟩ := exists_norm_Ad_QpStep_sub_one_le G h
  obtain ⟨d₂, hd₂, C₂, hC₂, H₂⟩ := exists_norm_Ad_straightLiftT_sub_unitTranspose_le G h
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, C₁ + C₂, by positivity, ?_⟩
  intro m k j hj hn U u y ε M hε hεd hU hu hb s hs μ
  have h₁ := H₁ hn hε (hεd.trans (min_le_left _ _)) hU hu hb (hs μ)
  have h₂ := H₂ hj hn hε (hεd.trans (min_le_right _ _)) hU hu hb hs μ
  rw [← unitTranspose_blockIndex hj μ] at h₁
  set p := up h m k j y
  have e : Ad (u p) ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ • ∑ b, ((if blockIndex hj b = y then 1 else 0) -
        straightLiftWeight hj μ b y) • Ad ((u p)⁻¹ * u b) (s μ b)) =
      unitTranspose (fun _ b y ↦ if blockIndex hj b = y then 1 else 0) μ (AdF0 u (s μ)) y -
        unitTranspose (straightLiftWeight hj) μ (AdF1 u s μ) y := by
    have hA (r : ℝ) (Z : Mat) : Ad (u p) (r • Z) = r • Ad (u p) Z := by
      rw [← Complex.coe_smul, Ad_smul, Complex.coe_smul]
    rw [unitTranspose_apply, unitTranspose_apply, ← smul_sub, ← sum_sub_distrib, hA, Ad_sum]
    refine congrArg _ (sum_congr rfl fun b _ ↦ ?_)
    rw [hA, ← Ad_mul, mul_inv_cancel_left, sub_smul]
    rfl
  rw [← G.opNorm_Ad (hu p), Ad_sub, Ad_sub, e]
  calc _ = ‖(Ad (u p) (QpStep h m k j U (s μ) y) -
          unitTranspose (fun _ b y ↦ if blockIndex hj b = y then 1 else 0) μ (AdF0 u (s μ)) y) -
        (Ad (u p) (straightLiftT U hj ⊤ s μ y) -
          unitTranspose (straightLiftWeight hj) μ (AdF1 u s μ) y)‖ := by
        congr 1
        abel
    _ ≤ C₁ * ε * M + C₂ * ε * M := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

/-- **The summation by parts of the comparison by duality** (Supplement `lem:two-run-vertex`): if
the coefficients `p b y` are the divergence of the flow `a`, then pairing with `φ` moves the
difference to `φ`. -/
theorem sum_sum_mul_eq_of_flow {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n] {p : ι → Site n → ℝ}
    {a : ι → Fin 4 → Site n → ℝ} (ha : ∀ b y, p b y = ∑ ρ, (a b ρ (y - unit n ρ) - a b ρ y))
    (φ : ι → Site n → ℂ) :
    ∑ y, ∑ b, (p b y : ℂ) * φ b y =
      ∑ y, ∑ ρ, ∑ b, (a b ρ y : ℂ) * (φ b (y + unit n ρ) - φ b y) := by
  have shift (b : ι) (ρ : Fin 4) : ∑ y, (a b ρ (y - unit n ρ) : ℂ) * φ b y =
      ∑ y, (a b ρ y : ℂ) * φ b (y + unit n ρ) :=
    (Fintype.sum_equiv (Equiv.addRight (unit n ρ)) _ _ fun y ↦ by simp).symm
  have row (b : ι) : ∑ y, (p b y : ℂ) * φ b y =
      ∑ ρ, ∑ y, (a b ρ y : ℂ) * (φ b (y + unit n ρ) - φ b y) := by
    simp only [ha, Complex.ofReal_sum, Complex.ofReal_sub, sum_mul, sub_mul]
    rw [sum_comm]
    simp only [sum_sub_distrib, shift, mul_sub]
  rw [sum_comm, sum_congr rfl fun b _ ↦ row b, sum_comm, sum_congr rfl fun ρ _ ↦ sum_comm]
  exact sum_comm

/-- **The block average against the transposed lift, by duality**, one step (Supplement, the proof
of `lem:two-run-vertex`, "Comparison by duality"): for a function `v` of the coarse sites which
vanishes outside `X` and a form `s` bounded by `M` within `6L` of the centres of the sites of `X`,
where the plaquettes are at most `ω`, the pairing of `Q'(U)s_μ - (𝓛ᵀs)_μ` with `v` is at most
`C M` times the sum of the covariant differences of `v`, with the averaged links, and of `ω |v|`. -/
theorem exists_norm_sum_QpStep_sub_straightLiftT_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {m k j : ℕ} (hj : j < k), 2 * (6 * (2 * h + 1)) + 1 < nn h m k j →
      ∀ {U : Config N (nn h m k j)} {X : Set (Site (nn h m k (j + 1)))} {ω M : ℝ}, 0 ≤ ω → ω ≤ c →
      IsGField G U →
      PlaqBoundHS U {z | ∃ x ∈ X, dinf z (up h m k j x) ≤ 6 * (2 * h + 1)} ω →
      ∀ {s : Form1 N (nn h m k j)} {v : Form0 N (nn h m k (j + 1))},
      (∀ μ z, (∃ x ∈ X, dinf z (up h m k j x) ≤ 6 * (2 * h + 1)) → ‖s μ z‖ ≤ M) →
      (∀ x ∉ X, v x = 0) → ∀ μ,
      ‖∑ y, ntr ((QpStep h m k j U (s μ) y - straightLiftT U hj ⊤ s μ y) * v y)‖ ≤
        C * M * ∑ y, (∑ κ, ‖Ad (avgM U (up h m k j y) κ h) (v (y + unit _ κ)) - v y‖ +
          ω * ‖v y‖) := by
  obtain ⟨d, hd, C₁, hC₁, H⟩ := exists_norm_QpStep_sub_straightLiftT_sub_le G h
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.succ_pos (2 * h)
  have hL₀ : 0 < L := by linarith
  set T : ℝ := 36 * L * Real.sqrt N with hT
  have hT₀ : 0 ≤ T := by positivity
  set A : ℝ := (9 * L) ^ 4 * (4 * L) with hA
  have hA₀ : 0 < A := by positivity
  refine ⟨min d (1 / (1024 * L)) / (T + 1), by positivity, C₁ * T + A * (1 + 1920 * L * T),
    by positivity, ?_⟩
  intro m k j hj hn U X ω M hω hωc hU hP s v hs hv μ
  have hn' : 4 * h + 4 ≤ nn h m k j := by omega
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hv₀ : v = 0 := funext fun x ↦ hv x (Set.notMem_empty x)
    simp [hv₀, Ad, ntr]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hs 0 (up h m k j x₀) ⟨x₀, hx₀, by simp⟩)
  set ε : ℝ := T * ω with hε
  have hε₀ : 0 ≤ ε := by positivity
  have hεd : ε ≤ min d (1 / (1024 * L)) := by
    have := (le_div_iff₀ (by positivity)).1 hωc
    linarith
  have hε₁ : 1024 * L * ε ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hεd.trans (min_le_right _ _))
    linarith
  -- a gauge at each coarse site
  have hgauge (y : Site (nn h m k (j + 1))) : ∃ u : Site (nn h m k j) → GLN,
      (∀ z, u z ∈ G.carrier) ∧ (y ∈ X → ∀ c ∈ bondsIn (siteBox (up h m k j y) (6 * (2 * h + 1))),
        ‖(U.gauge u c.1 c.2 : Mat) - 1‖ ≤ ε) := by
    by_cases hy : y ∈ X
    · obtain ⟨u, hu, hb⟩ := exists_gauge_siteBox_of_plaqBoundHS hn hU
        (hP.mono (fun z hz ↦ ⟨y, hy, mem_siteBox.1 hz⟩) le_rfl)
      refine ⟨u, hu, fun _ c hc ↦ (hb c hc).trans_eq ?_⟩
      rw [hε, hT, hL]
      push_cast
      ring
    · exact ⟨1, fun _ ↦ G.carrier.one_mem, fun hy' ↦ absurd hy' hy⟩
  choose u hu hb using hgauge
  have hvX {y} (hy : v y ≠ 0) : y ∈ X := by_contra fun hn ↦ hy (hv y hn)
  let p (b : Site (nn h m k j)) (y : Site (nn h m k (j + 1))) : ℝ :=
    (if blockIndex hj b = y then 1 else 0) - straightLiftWeight hj μ b y
  let τ (y : Site (nn h m k (j + 1))) (b : Site (nn h m k j)) : GLN :=
    (u y (up h m k j y))⁻¹ * u y b
  let S (y : Site (nn h m k (j + 1))) : Mat := (L ^ 4)⁻¹ • ∑ b, p b y • Ad (τ y b) (s μ b)
  let φ (b : Site (nn h m k j)) (y : Site (nn h m k (j + 1))) : ℂ :=
    ntr (s μ b * Ad (τ y b)⁻¹ (v y))
  -- the two maps are means of transported values
  have hlocal (y) : ‖ntr ((QpStep h m k j U (s μ) y - straightLiftT U hj ⊤ s μ y) * v y) -
      ntr (S y * v y)‖ ≤ C₁ * ε * M * ‖v y‖ := by
    rcases eq_or_ne (v y) 0 with h0 | h0
    · simp [h0, ntr]
    have hy := hvX h0
    have hsub : siteBox (up h m k j y) (5 * (2 * h + 1)) ⊆
      siteBox (up h m k j y) (6 * (2 * h + 1)) := siteBox_mono _ (by omega)
    rw [← ntr_sub, ← sub_mul]
    refine (RetainedUnit.norm_ntr_le_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact H hj hn' hε₀ (hεd.trans (min_le_left _ _)) hU (hu y)
      (fun c hc ↦ hb y hy c (mem_bondsIn.2 ((mem_bondsIn.1 hc).imp (hsub ·) (hsub ·))))
      (fun κ z hz ↦ hs κ z ⟨y, hy, mem_siteBox.1 (hsub hz)⟩) μ
  have hS (y) : ntr (S y * v y) = ((L ^ 4)⁻¹ : ℝ) * ∑ b, (p b y : ℂ) * φ b y := by
    simp only [S, φ]
    rw [← Complex.coe_smul, smul_mul_assoc, ntr_smul, sum_mul, ntr_sum]
    refine congrArg _ (sum_congr rfl fun b _ ↦ ?_)
    rw [← Complex.coe_smul, smul_mul_assoc, ntr_smul, ntr_Ad_mul]
  obtain ⟨a, ha, has, hflow⟩ := exists_flow_of_isUnitStencil (m := m) (isUnitStencil_blockIndex hj)
    (isUnitStencil_straightLiftWeight h m hj) hj μ
  -- the differences of the pairings with the transported values of `v`
  let E (y : Site (nn h m k (j + 1))) (ρ : Fin 4) : ℝ :=
    ‖Ad (avgM U (up h m k j y) ρ h) (v (y + unit _ ρ)) - v y‖ +
      240 * L * ε * (‖v y‖ + ‖v (y + unit _ ρ)‖)
  have hE₀ (y ρ) : 0 ≤ E y ρ := by positivity
  have hdiff {b ρ y} (hab : a b ρ y ≠ 0) : ‖φ b (y + unit _ ρ) - φ b y‖ ≤ M * E y ρ := by
    have hby := has b ρ y hab
    have hby' : dinf b (up h m k j (y + unit _ ρ)) ≤ 6 * (2 * h + 1) := by
      have h₁ := (dinf_up_le hj y (y + unit _ ρ)).trans
        (mul_le_of_le_one_right (by omega) (by rw [dinf_comm]; exact dinf_add_unit y ρ))
      exact (dinf_triangle _ (up h m k j y) _).trans (by omega)
    by_cases hX : y ∈ X ∨ y + unit _ ρ ∈ X
    · have hsb : ‖s μ b‖ ≤ M := hs μ b (hX.elim (fun hy ↦ ⟨y, hy, hby.trans (by omega)⟩)
        fun hy ↦ ⟨_, hy, hby'⟩)
      rw [← ntr_sub, ← mul_sub]
      exact (RetainedUnit.norm_ntr_le_mul _ _).trans (mul_le_mul hsb
        (norm_Ad_inv_transport_sub_le hj (by omega) hU (hu y) (hu _) hε₀ hε₁
          (fun h0 ↦ hb y (hvX h0)) (fun h0 ↦ hb _ (hvX h0)) hby) (norm_nonneg _) hM)
    · rw [not_or] at hX
      simp only [φ, hv _ hX.1, hv _ hX.2]
      simpa [Ad, ntr] using mul_nonneg hM (hE₀ y ρ)
  have hrow (y ρ) : ‖∑ b, (a b ρ y : ℂ) * (φ b (y + unit _ ρ) - φ b y)‖ ≤ A * (M * E y ρ) := by
    have hME := mul_nonneg hM (hE₀ y ρ)
    refine (norm_sum_le_of_le _ fun b _ ↦ (?_ : _ ≤ |a b ρ y| * (M * E y ρ))).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases eq_or_ne (a b ρ y) 0 with h0 | h0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hdiff h0) (abs_nonneg _)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_abs_le_of_support (fun b ↦ ha b ρ y) fun b ↦ has b ρ y) hME
  -- the sum of `|v|` over the shifted sites
  have hshift (ρ : Fin 4) : ∑ y, ‖v (y + unit _ ρ)‖ = ∑ y, ‖v y‖ :=
    Fintype.sum_equiv (Equiv.addRight (unit _ ρ)) _ _ fun _ ↦ rfl
  set V := ∑ y, ‖v y‖ with hV
  have hV₀ : 0 ≤ V := by positivity
  set D := ∑ y, ∑ ρ, ‖Ad (avgM U (up h m k j y) ρ h) (v (y + unit _ ρ)) - v y‖ with hD
  have hD₀ : 0 ≤ D := by positivity
  have hsumE : ∑ y, ∑ ρ, E y ρ = D + 1920 * L * ε * V := by
    simp only [E, sum_add_distrib, ← mul_sum]
    rw [sum_comm (f := fun y ρ ↦ ‖v (y + unit _ ρ)‖), sum_congr rfl fun ρ _ ↦ hshift ρ]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← hV, ← hD]
    push_cast
    ring
  have hmain : ‖∑ y, ntr (S y * v y)‖ ≤ A * M * (D + 1920 * L * ε * V) := by
    rw [sum_congr rfl fun y _ ↦ hS y, ← mul_sum, sum_sum_mul_eq_of_flow hflow φ, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (one_le_pow₀ hL₁))).trans ?_
    refine (norm_sum_le_of_le _ fun y _ ↦ norm_sum_le_of_le _ fun ρ _ ↦ hrow y ρ).trans_eq ?_
    rw [← hsumE, mul_assoc]
    simp only [mul_sum]
  have herr : ‖∑ y, ntr ((QpStep h m k j U (s μ) y - straightLiftT U hj ⊤ s μ y) * v y) -
      ∑ y, ntr (S y * v y)‖ ≤ C₁ * ε * M * V := by
    rw [← sum_sub_distrib, hV, mul_sum]
    exact norm_sum_le_of_le _ fun y _ ↦ hlocal y
  rw [sum_add_distrib, ← mul_sum, ← hV, ← hD]
  have h₁ := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hmain herr)
  refine h₁.trans ?_
  have h₂ : 0 ≤ C₁ * T * M * D := by positivity
  have h₃ : 0 ≤ A * M * (1920 * L * T) * D := by positivity
  have h₄ : 0 ≤ A * M * (ω * V) := by positivity
  rw [hε]
  linarith

end MultiscaleAverages

end CoreLean
