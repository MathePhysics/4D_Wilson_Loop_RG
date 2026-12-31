module

public import CoreLean.ShortestExists
public import CoreLean.WalkUnitsH
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction
public import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# Smoothness over a gauge field — the field in Core `lem:base-smooth`

## Main definitions

* `IsGeodesicallyConvexAt` asks that the boxes of nearby sites lie in the set.
* `BaseComponent` measures a single component in a real unit, with shortest-path transports.
* `BaseSmooth.Field` records (S1) and (S2) in that unit, allowing numerical factors.

## Main results

`BaseComponent.plain` removes the transport. `BaseSmooth.Field.of_covariant` also changes
the background in the gradient. `BaseSmooth.Field.movedForm` bounds the logarithm of a product.
`norm_sub_le_of_norm_Dfw_le` telescopes bounded first differences along a shortest path.

## Implementation notes

Every estimate uses only the bonds and plaquettes present. Since `j ≥ 1`, we have
`3 a₀ ≤ a`, hence the arguments of the logarithm have norm at most `1/48` at the full
threshold `t + τ ≤ 1/16`. The four-point estimate for the logarithm controls its first
differences directly, without a Lipschitz assumption on the first differences of the inputs.

## References

Core `def:smooth-pair`, `lem:base-smooth`, `lem:product`, `lem:covariance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa SpaceStability

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {Q : Finset (Site S.size)}
  {a t τ β β' : ℝ} {U : Config N S.size} {A B : Form1 N S.size} {x z : Site S.size}

/-- The box condition for Core `lem:base-smooth`. At distance at most `a`, all sites
between the endpoints in the torus metric must belong to `Q`. Injectivity of the cover
alone need not ensure this for a cube wider than half the torus. -/
def IsGeodesicallyConvexAt (Q : Finset (Site S.size)) (a : ℝ) : Prop :=
  ∀ ⦃x z⦄, x ∈ Q → z ∈ Q → S.spacing 0 * d1 x z ≤ a →
    ∀ p, d1 x p + d1 p z = d1 x z → p ∈ Q

/-- For Core `lem:base-smooth`, a cube of side less than half the torus works at every unit. -/
theorem isGeodesicallyConvexAt_siteBox (c : Site S.size) {ρ : ℕ} (hρ : 4 * ρ < S.size)
    (a : ℝ) : IsGeodesicallyConvexAt (siteBox c ρ) a := by
  intro x z hx hz _ p hp
  refine mem_siteBox.2 (Finset.sup_le fun i _ ↦ ?_)
  have h := coord_between hp i
  let X := (x i - c i).valMinAbs
  let Z := (z i - c i).valMinAbs
  let D := (p i - x i).valMinAbs
  let E := (z i - p i).valMinAbs
  have hX : X.natAbs ≤ ρ := (cd_le_dinf x c i).trans (mem_siteBox.1 hx)
  have hZ : Z.natAbs ≤ ρ := (cd_le_dinf z c i).trans (mem_siteBox.1 hz)
  have e : D.natAbs + E.natAbs = (X - Z).natAbs := by
    rw [cd_sub_comm (x i), cd_sub_comm (p i) (z i)] at h
    have hxz : x i - z i = ((X - Z : ℤ) : ZMod S.size) := by
      simp only [X, Z, Int.cast_sub, ZMod.coe_valMinAbs]
      ring
    rw [hxz, cd_intCast_eq (by omega)] at h
    exact h
  have ed : X + D = Z - E := by
    apply (ZMod.intCast_eq_intCast_iff_of_abs_sub_lt (n := S.size)
      (by rw [abs_lt]; constructor <;> omega)).mp
    simp only [X, Z, D, E, Int.cast_add, Int.cast_sub, ZMod.coe_valMinAbs]
    ring
  have ep : p i - c i = ((X + D : ℤ) : ZMod S.size) := by
    simp only [X, D, Int.cast_add, ZMod.coe_valMinAbs]
    ring
  rw [ep]
  exact (cd_intCast_le _).trans (by omega)

/-- A component of `∇_U 𝐒`, `K` or `ψ` in Core `lem:base-smooth`. The predicate `P` selects
the sites where this component is defined. We allow separate bounds for the components
in each sum. The unit `a` need not be a lattice spacing. -/
structure BaseComponent (U : Config N S.size) (P : Site S.size → Prop)
    (a β τ : ℝ) (f : Form0 N S.size) : Prop where
  norm_le : ∀ x, P x → ‖f x‖ ≤ τ / a ^ 2
  holder : ∀ x z, P x → P z → 0 < d1 x z → S.spacing 0 * d1 x z ≤ a →
    ∀ γ, IsShortest x z γ →
      ‖Ad (U.hol γ) (f z) - f x‖ ≤ τ / a ^ 2 * (S.spacing 0 * d1 x z / a) ^ β

namespace BaseComponent

variable {P : Site S.size → Prop} {f : Form0 N S.size}

/-- Covariance of the two bounds of Core `lem:base-smooth`, by `lem:covariance`. -/
theorem gauge (H : BaseComponent U P a β τ f) (u : Site S.size → G.carrier) :
    BaseComponent (U.gauge fun x ↦ u x) P a β τ (AdF0 (fun x ↦ u x) f) where
  norm_le x hx := by rw [AdF0, G.opNorm_Ad (u x).2]; exact H.norm_le x hx
  holder x z hx hz h₀ hd γ hγ := by
    rw [AdF0, AdF0, Ad_hol_gauge_sub hγ.isPathFromTo, G.opNorm_Ad (u x).2]
    exact H.holder x z hx hz h₀ hd γ hγ

end BaseComponent

namespace BaseSmooth

/-- The untransported bounds (S1), (S2) of Core `def:smooth-pair` in unit `a`,
with room for the change of background. -/
structure Field (Q : Finset (Site S.size)) (a β t : ℝ) (A : Form1 N S.size) : Prop where
  norm_le : ∀ b ∈ bondsIn Q, ‖A b.1 b.2‖ ≤ t / a
  grad : ∀ x μ ν, plaqCorners x μ ν ⊆ Q →
    ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤ 2 * (t / a ^ 2)
  holder : ∀ x z μ ν, plaqCorners x μ ν ⊆ Q → plaqCorners z μ ν ⊆ Q →
    S.spacing 0 * d1 x z ≤ a →
    ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) z - Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
      8 * (t / a ^ 2) * (S.spacing 0 * d1 x z / a) ^ β

/-- Fine-bond radius at the threshold of Core `lem:base-smooth`. -/
theorem small (ha : 3 * S.spacing 0 ≤ a) (ht : t ≤ 1 / 16) :
    S.spacing 0 * (t / a) ≤ 1 / 48 := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 < a := by linarith
  rw [← mul_div_assoc, div_le_iff₀ ha']
  nlinarith

/-- The change of the first difference at one bond in Core `lem:base-smooth`. -/
theorem Dfw_eq_add_efun {μ : Fin 4} (f : Form0 N S.size)
    (h : U μ x = expU ((Complex.I * S.spacing 0) • A μ x)) :
    Dfw (S.spacing 0 : ℂ) U μ f x = Dfw (S.spacing 0 : ℂ) 1 μ f x +
      efun (S.spacing 0) (A μ x) (f (x + unit _ μ)) := by
  simp only [Dfw, efun, h, Pi.one_apply, Ad_one, mul_smul, Complex.coe_smul,
    ← Complex.ofReal_inv, ← smul_add]
  congr 1
  abel

end BaseSmooth

/-- A shortest path between close sites stays inside (Core `lem:base-smooth`). -/
theorem IsGeodesicallyConvexAt.path (hQ : IsGeodesicallyConvexAt Q a)
    (hx : x ∈ Q) (hz : z ∈ Q) (hd : S.spacing 0 * d1 x z ≤ a)
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) :
    ∀ b ∈ γ, b.site ∈ Q ∧ b.plus ∈ Q := fun b hb ↦
  ⟨hQ hx hz hd _ (between_of_shortest hγ b hb).1, hQ hx hz hd _ (between_of_shortest hγ b hb).2⟩

open BaseSmooth

/-- Remove the transport and lower the exponent in Core `lem:base-smooth`.
For distant sites use twice the supremum. -/
theorem BaseComponent.plain {P : Site S.size → Prop} {f : Form0 N S.size}
    (H : BaseComponent U P a β τ f) (hP : ∀ x, P x → x ∈ Q)
    (hQ : IsGeodesicallyConvexAt Q a) (ha : 3 * S.spacing 0 ≤ a) (ht : t ≤ 1 / 16)
    (hU : ∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier)
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((Complex.I * S.spacing 0) • A b.1 b.2))
    (hA : ∀ b ∈ bondsIn Q, ‖A b.1 b.2‖ ≤ t / a)
    (hβ : β' ∈ Set.Icc (0 : ℝ) 1) (hle : β' ≤ β) (hx : P x) (hz : P z) :
    ‖f z - f x‖ ≤ 2 * (τ / a ^ 2) * (S.spacing 0 * d1 x z / a) ^ β' := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 < a := by linarith
  have hm := (norm_nonneg _).trans (H.norm_le x hx)
  by_cases hd : S.spacing 0 * d1 x z ≤ a
  · rcases Nat.eq_zero_or_pos (d1 x z) with h | h
    · rw [eq_of_d1_eq_zero h, sub_self, norm_zero]
      positivity
    obtain ⟨γ, hγ⟩ := exists_shortest x z
    have hpath := hQ.path (hP x hx) (hP z hz) hd hγ
    let V : Config N S.size := fun μ y ↦ if (μ, y) ∈ bondsIn Q then U μ y else 1
    have hv : IsGField G V := fun μ y ↦ by
      unfold V
      split
      · exact hU (μ, y) ‹_›
      · exact G.carrier.one_mem
    have hv' : EqOnBondsIn Q V U := fun b hb ↦ ite_eq_left hb
    have hdif := norm_transport_sub_le_of_mem hv hγ hpath (f := fun _ ↦ f z)
      (δ := S.spacing 0 / a * (τ / a ^ 2)) fun b hb _ _ ↦ by
        rw [hv' b hb, he b hb, mul_smul]
        have h1 : ‖(S.spacing 0 : ℂ) • A b.1 b.2‖ ≤ S.spacing 0 * (t / a) := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
          gcongr
          exact hA b hb
        refine (norm_Ad_exp_sub_le (h1.trans ((small ha ht).trans (by norm_num))) _).trans ?_
        refine mul_le_mul ?_ (H.norm_le z hz) (norm_nonneg _) (by positivity)
        have h2 : S.spacing 0 * (t / a) ≤ S.spacing 0 / a * (1 / 16) := by
          rw [← mul_div_assoc, div_mul_eq_mul_div]
          gcongr
        linarith [div_pos h₀ ha']
    rw [Config.hol_congr hv' hpath] at hdif
    have hr : S.spacing 0 * d1 x z / a ≤ 1 := (div_le_one ha').2 hd
    have hr₀ : 0 ≤ S.spacing 0 * d1 x z / a := by positivity
    have hr' {b : ℝ} (hb : β' ≤ b) :=
      Real.rpow_le_rpow_of_exponent_ge' hr₀ hr hβ.1 hb
    have hr1 := hr' hβ.2
    rw [Real.rpow_one] at hr1
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad (U.hol γ) (f z)) _).trans ?_
    rw [norm_sub_rev (f z), two_mul, add_mul]
    refine add_le_add (hdif.trans ?_) ((H.holder x z hx hz h hd γ hγ).trans
      (mul_le_mul_of_nonneg_left (hr' hle) hm))
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hr1 hm)
  · have hr := Real.one_le_rpow ((one_le_div ha').2 (le_of_not_ge hd)) hβ.1
    refine (norm_sub_le _ _).trans ((add_le_add (H.norm_le z hz) (H.norm_le x hx)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) hr

/-- **Telescoping the first differences** (Core `lem:base-smooth`, "The field";
`lem:cell-smooth`, "The linear gauge"): if the first differences of `𝐀` at the trivial gauge
field are at most `g` on the plaquettes of `Q`, then `‖𝐀_ν(z) - 𝐀_ν(x)‖ ≤ |z - x|₁ a₀ g` for two
bonds of the direction `ν` of `Q` whose sites are close enough for `Q` to contain the shortest
paths between them.  The gauge group `G` only supplies the trivial gauge field. -/
theorem norm_sub_le_of_norm_Dfw_le (G : GaugeGroup N) {g : ℝ}
    (hg : ∀ x μ ν, plaqCorners x μ ν ⊆ Q → ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤ g)
    (hQ : IsGeodesicallyConvexAt Q a) {ν : Fin 4} (hx : (ν, x) ∈ bondsIn Q)
    (hz : (ν, z) ∈ bondsIn Q) (hd : S.spacing 0 * d1 x z ≤ a) :
    ‖A ν z - A ν x‖ ≤ d1 x z * (S.spacing 0 * g) := by
  let X := Q.filter fun y ↦ y + unit _ ν ∈ Q
  have hX : IsGeodesicallyConvexAt X a := by
    intro y w hy hw hd' p hp
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
    obtain ⟨hw, hw'⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hQ hy hw hd' p hp, hQ hy' hw' (by
      rwa [WalkLocal.d1_add_add]) _ (by simpa only [WalkLocal.d1_add_add] using hp)⟩
  obtain ⟨γ, hγ⟩ := exists_shortest x z
  have hpath := hX.path (Finset.mem_filter.2 (mem_bondsIn.1 hx))
    (Finset.mem_filter.2 (mem_bondsIn.1 hz)) hd hγ
  rw [← Ad_one (A ν z), ← Config.hol_one γ]
  refine norm_transport_sub_le_of_mem (IsGField.one (G := G)) hγ hpath fun b hb _ _ ↦ ?_
  obtain ⟨h, h'⟩ := mem_bondsIn.1 hb
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 h
  obtain ⟨h₃, h₄⟩ := Finset.mem_filter.1 h'
  rw [norm_Ad_sub_eq]
  exact mul_le_mul_of_nonneg_left (hg _ _ _ (plaqCorners_subset_iff.2
    ⟨h₁, h₃, h₂, h₄⟩)) (S.spacing_pos 0).le

namespace BaseSmooth.Field

/-- Ordinary first differences of the field over the smooth background (Core
`lem:base-smooth`). The error is the commutator `efun` evaluated at the far endpoint. -/
theorem of_covariant (hQ : IsGeodesicallyConvexAt Q a) (ha : 3 * S.spacing 0 ≤ a)
    (ht : t ≤ 1 / 16) (hτ : 0 ≤ τ) (hβ : β' ∈ Set.Icc (0 : ℝ) 1) (hle : β' ≤ β)
    (hU : ∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier)
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((Complex.I * S.spacing 0) • A b.1 b.2))
    (H : BaseSmooth.Field Q a β' t A) (hb : ∀ b ∈ bondsIn Q, ‖B b.1 b.2‖ ≤ τ / a)
    (hg : ∀ μ ν, BaseComponent U (fun x ↦ plaqCorners x μ ν ⊆ Q) a β τ
      (Dfw (S.spacing 0 : ℂ) U μ (B ν))) : BaseSmooth.Field Q a β' τ B := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 < a := by linarith
  have hs (b) (h : b ∈ bondsIn Q) : S.spacing 0 * ‖A b.1 b.2‖ ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_left (H.norm_le b h) h₀.le).trans ((small ha ht).trans (by norm_num))
  have grad x μ ν (hx : plaqCorners x μ ν ⊆ Q) :
      ‖Dfw (S.spacing 0 : ℂ) 1 μ (B ν) x‖ ≤ 2 * (τ / a ^ 2) := by
    obtain ⟨p, q, -, r⟩ := plaqCorners_subset_iff.1 hx
    have h : (μ, x) ∈ bondsIn Q := mem_bondsIn.2 ⟨p, q⟩
    have heq := Dfw_eq_add_efun (A := A) (B ν) (he (μ, x) h)
    rw [eq_sub_of_add_eq heq.symm]
    refine (norm_sub_le _ _).trans ((add_le_add ((hg μ ν).norm_le x hx)
      (efun_bound h₀ (hs _ h) _)).trans ?_)
    have hv := hb (ν, x + unit _ μ) (mem_bondsIn.2 ⟨q, r⟩)
    calc
      _ ≤ τ / a ^ 2 + 8 * ((1 / 16) / a) * (τ / a) := by
        have hw := (H.norm_le _ h).trans (div_le_div_of_nonneg_right ht ha'.le)
        gcongr
      _ ≤ _ := by field_simp; linarith
  refine ⟨hb, grad, ?_⟩
  intro x z μ ν hx hz hd
  obtain ⟨p, q, -, r⟩ := plaqCorners_subset_iff.1 hx
  obtain ⟨p', q', -, r'⟩ := plaqCorners_subset_iff.1 hz
  have h : (μ, x) ∈ bondsIn Q := mem_bondsIn.2 ⟨p, q⟩
  have h' : (μ, z) ∈ bondsIn Q := mem_bondsIn.2 ⟨p', q'⟩
  have hcov := (hg μ ν).plain (fun _ hp ↦ (plaqCorners_subset_iff.1 hp).1)
    hQ ha ht hU he H.norm_le hβ hle hx hz
  rw [Dfw_eq_add_efun (A := A) _ (he _ h'), Dfw_eq_add_efun (A := A) _ (he _ h),
    add_sub_add_comm] at hcov
  have hdiff := efun_lipschitz h₀ (hs _ h) (hs _ h') (B ν (x + unit _ μ)) (B ν (z + unit _ μ))
  have hB := norm_sub_le_of_norm_Dfw_le G grad hQ (ν := ν) (mem_bondsIn.2 ⟨q, r⟩)
    (mem_bondsIn.2 ⟨q', r'⟩)
    (by rwa [WalkLocal.d1_add_add])
  rw [WalkLocal.d1_add_add] at hB
  have hA := norm_sub_le_of_norm_Dfw_le G H.grad hQ h h' hd
  have hE : ‖efun (S.spacing 0) (A μ z) (B ν (z + unit _ μ)) -
      efun (S.spacing 0) (A μ x) (B ν (x + unit _ μ))‖ ≤
      2 * (τ / a ^ 2) * (S.spacing 0 * d1 x z / a) := by
    refine hdiff.trans ?_
    have hv := hb (ν, x + unit _ μ) (mem_bondsIn.2 ⟨q, r⟩)
    have hw := H.norm_le _ h'
    have ht₀ : 0 ≤ t := (mul_nonneg (norm_nonneg _) ha'.le).trans ((le_div_iff₀ ha').1 hw)
    calc
      _ ≤ 8 * ((1 / 16) / a) * (d1 x z * (S.spacing 0 * (2 * (τ / a ^ 2)))) +
          8 * (d1 x z * (S.spacing 0 * (2 * ((1 / 16) / a ^ 2)))) * (τ / a) := by
            gcongr
            · exact hw.trans (by gcongr)
            · exact hA.trans (by gcongr)
      _ = _ := by ring
  have hr := Real.rpow_le_rpow_of_exponent_ge' (by positivity)
    ((div_le_one ha').2 hd) hβ.1 hβ.2
  rw [Real.rpow_one] at hr
  have := hE.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have hh := norm_le_insert' (Dfw (S.spacing 0 : ℂ) 1 μ (B ν) z -
    Dfw (S.spacing 0 : ℂ) 1 μ (B ν) x) (-(efun (S.spacing 0) (A μ z) (B ν (z + unit _ μ)) -
      efun (S.spacing 0) (A μ x) (B ν (x + unit _ μ))))
  rw [sub_neg_eq_add, norm_neg] at hh
  linarith [norm_nonneg (Dfw (S.spacing 0 : ℂ) 1 μ (B ν) z -
    Dfw (S.spacing 0 : ℂ) 1 μ (B ν) x)]

/-- Monotonicity of the field bounds of Core `lem:base-smooth`. -/
theorem mono (H : BaseSmooth.Field Q a β t A) (ha : 0 < a) (h : t ≤ τ) :
    BaseSmooth.Field Q a β τ A where
  norm_le b hb := (H.norm_le b hb).trans (by gcongr)
  grad x μ ν hx := (H.grad x μ ν hx).trans (by gcongr)
  holder x z μ ν hx hz hd := (H.holder x z μ ν hx hz hd).trans (by
    have := S.spacing_pos 0
    gcongr)

/-- The field increment over one fine bond, in the variables of `lem:product`. -/
private theorem step (H : BaseSmooth.Field Q a β t A) {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ Q) :
    ‖A ν (x + unit _ μ) - A ν x‖ ≤ S.spacing 0 * (2 * (t / a ^ 2)) := by
  have he := norm_Ad_sub_eq (U := 1) (c := A) (x := x) μ ν
  rw [Pi.one_apply, Pi.one_apply, Ad_one] at he
  exact he.trans_le (mul_le_mul_of_nonneg_left (H.grad _ _ _ hx) (S.spacing_pos 0).le)

/-- The four bond values entering the difference of two gradients in `lem:base-smooth`. -/
private theorem rectangle (H : BaseSmooth.Field Q a β t A) {μ ν : Fin 4}
    (hx : plaqCorners x μ ν ⊆ Q) (hz : plaqCorners z μ ν ⊆ Q)
    (hd : S.spacing 0 * d1 x z ≤ a) :
    ‖A ν (z + unit _ μ) - A ν (x + unit _ μ) - A ν z + A ν x‖ ≤
      S.spacing 0 * (8 * (t / a ^ 2) * (S.spacing 0 * d1 x z / a) ^ β) := by
  have h₀ := S.spacing_pos 0
  have H' := H.holder x z μ ν hx hz hd
  simp only [Dfw, Pi.one_apply, Ad_one, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg h₀.le, inv_mul_le_iff₀ h₀] at H'
  convert H' using 2
  abel

open NearDataPsi

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A first difference from the four-point estimate of Core `lem:product`. -/
private theorem psiP_lipschitz {v w : Mat × Mat} (hv : ‖v‖ ≤ 1 / 48) (hw : ‖w‖ ≤ 1 / 48) :
    ‖psiP w - psiP v‖ ≤ 18 * ‖w - v‖ := by
  have h := psi_second_diff_of_le hv hv hv hw
  rw [sub_add_cancel, sub_add_cancel, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at h
  nlinarith [norm_sub_le w v, norm_nonneg (w - v)]

/-- **The logarithm of a product on the cube** (Core `lem:base-smooth`, "The field").
The two inputs satisfy the same component bounds, for instance with `t` the sum of
their constants. The second difference is taken before division by the fine spacing. -/
theorem movedForm (G : GaugeGroup N) (hQ : IsGeodesicallyConvexAt Q a)
    (ha : 3 * S.spacing 0 ≤ a) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16))
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (H : BaseSmooth.Field Q a β t A) (H' : BaseSmooth.Field Q a β t B) :
    BaseSmooth.Field Q a β (256 * t) (WilsonLoop.movedForm (S.spacing 0) A B) := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 < a := by linarith
  have ht₀ := ht.1
  let w (ν : Fin 4) (y : Site S.size) := (S.spacing 0 : ℂ) • (A ν y, B ν y)
  have hn (v : Mat × Mat) : ‖(S.spacing 0 : ℂ) • v‖ = S.spacing 0 * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hw (b) (hb : b ∈ bondsIn Q) : ‖w b.1 b.2‖ ≤ S.spacing 0 * (t / a) := by
    unfold w
    rw [hn]
    exact mul_le_mul_of_nonneg_left (max_le (H.norm_le _ hb) (H'.norm_le _ hb)) h₀.le
  have hsmall (b) (hb : b ∈ bondsIn Q) := (hw b hb).trans (small ha ht.2)
  have corners {y : Site S.size} {μ ν : Fin 4} (hy : plaqCorners y μ ν ⊆ Q) :
      ‖w ν y‖ ≤ 1 / 48 ∧ ‖w ν (y + unit _ μ)‖ ≤ 1 / 48 ∧
      ‖w ν (y + unit _ μ) - w ν y‖ ≤ S.spacing 0 * (S.spacing 0 * (2 * (t / a ^ 2))) := by
    obtain ⟨p, q, r, s⟩ := plaqCorners_subset_iff.1 hy
    refine ⟨hsmall (ν, y) (mem_bondsIn.2 ⟨p, r⟩),
      hsmall (ν, _) (mem_bondsIn.2 ⟨q, s⟩), ?_⟩
    unfold w
    rw [← smul_sub, hn]
    exact mul_le_mul_of_nonneg_left (max_le (H.step hy) (H'.step hy)) h₀.le
  have val (ν y) : WilsonLoop.movedForm (S.spacing 0) A B ν y =
      (S.spacing 0 : ℂ)⁻¹ • psiP (w ν y) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hb' := hw b hb
    have hs := hsmall b hb
    have h := norm_psi_le_mul (X := (w b.1 b.2).1) (Y := (w b.1 b.2).2)
      (by linarith [norm_fst_le (w b.1 b.2), norm_snd_le (w b.1 b.2)])
    rw [val, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le, inv_mul_le_iff₀ h₀]
    refine h.trans ?_
    have h₁ := (norm_fst_le _).trans hb'
    have h₂ := (norm_snd_le _).trans hb'
    rw [mul_div_assoc, mul_left_comm]
    linarith [norm_nonneg (w b.1 b.2)]
  · intro y μ ν hy
    obtain ⟨h, h', hs⟩ := corners hy
    have hk := (psiP_lipschitz h h').trans (mul_le_mul_of_nonneg_left hs (by norm_num))
    simp only [Dfw, Pi.one_apply, Ad_one, val, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg h₀.le, inv_mul_le_iff₀ h₀]
    refine hk.trans ?_
    rw [mul_div_assoc]
    nlinarith only [show 0 ≤ S.spacing 0 ^ 2 * (t / a ^ 2) by positivity]
  · intro y z μ ν hy hz hd
    obtain ⟨h₁, h₂, hs⟩ := corners hy
    obtain ⟨h₃, h₄, hs'⟩ := corners hz
    have key := psi_second_diff_of_le h₁ h₂ h₃ h₄
    have hv : ‖w ν (z + unit _ μ) - w ν (y + unit _ μ)‖ ≤
        S.spacing 0 * (d1 y z * (S.spacing 0 * (2 * (t / a ^ 2)))) := by
      obtain ⟨-, p, -, q⟩ := plaqCorners_subset_iff.1 hy
      obtain ⟨-, p', -, q'⟩ := plaqCorners_subset_iff.1 hz
      have hb : (ν, y + unit _ μ) ∈ bondsIn Q := mem_bondsIn.2 ⟨p, q⟩
      have hb' : (ν, z + unit _ μ) ∈ bondsIn Q := mem_bondsIn.2 ⟨p', q'⟩
      have hd' : S.spacing 0 * d1 (y + unit _ μ) (z + unit _ μ) ≤ a := by
        rwa [WalkLocal.d1_add_add]
      unfold w
      rw [← smul_sub, hn, ← WalkLocal.d1_add_add y z (unit _ μ)]
      exact mul_le_mul_of_nonneg_left
        (max_le (norm_sub_le_of_norm_Dfw_le G H.grad hQ hb hb' hd')
          (norm_sub_le_of_norm_Dfw_le G H'.grad hQ hb hb' hd')) h₀.le
    have hr : ‖w ν (z + unit _ μ) - w ν (y + unit _ μ) - w ν z + w ν y‖ ≤
        S.spacing 0 * (S.spacing 0 * (8 * (t / a ^ 2) * (S.spacing 0 * d1 y z / a) ^ β)) := by
      simp only [w, ← smul_sub, ← smul_add, hn]
      exact mul_le_mul_of_nonneg_left
        (max_le (H.rectangle hy hz hd) (H'.rectangle hy hz hd)) h₀.le
    simp only [Dfw, Pi.one_apply, Ad_one, val, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg h₀.le, inv_mul_le_iff₀ h₀]
    convert key.trans (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (max_le hs hs') (by norm_num)) hv
        (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hr (by norm_num))) |>.trans
      ?_ using 2
    · abel
    have hδ := Real.rpow_le_rpow_of_exponent_ge' (by positivity) ((div_le_one ha').2 hd)
      hβ.1 hβ.2
    rw [Real.rpow_one] at hδ
    have hδ' := mul_le_mul (small ha ht.2) hδ (by positivity) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hδ' (show 0 ≤ S.spacing 0 ^ 2 * (t / a ^ 2)
      by positivity)
    rw [mul_div_assoc (256 : ℝ)]
    have hpos : 0 ≤ S.spacing 0 ^ 2 * (t / a ^ 2) *
        (S.spacing 0 * d1 y z / a) ^ β := by positivity
    simp only [div_eq_mul_inv, ← inv_pow] at hh hpos ⊢
    linarith only [hh, hpos]

/-- Extend (S2) to all pairs of sites by using (S1) for distant pairs, as in
Core `lem:base-smooth`. -/
theorem holder_all (H : BaseSmooth.Field Q a β t A) (ha : 0 < a) (hβ : 0 ≤ β)
    {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ Q) (hz : plaqCorners z μ ν ⊆ Q) :
    ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) z - Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
      8 * (t / a ^ 2) * (S.spacing 0 * d1 x z / a) ^ β := by
  by_cases hd : S.spacing 0 * d1 x z ≤ a
  · exact H.holder x z μ ν hx hz hd
  have hr := Real.one_le_rpow ((one_le_div ha).2 (le_of_not_ge hd)) hβ
  have hm := (norm_nonneg _).trans (H.grad x μ ν hx)
  refine (norm_sub_le _ _).trans ((add_le_add (H.grad z μ ν hz) (H.grad x μ ν hx)).trans ?_)
  exact le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hr)

end BaseSmooth.Field

end CoreLean.WilsonLoop
