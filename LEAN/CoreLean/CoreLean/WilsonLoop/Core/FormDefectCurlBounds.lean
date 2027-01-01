module

public import CoreLean.WilsonLoop.Core.FormDefectCurl
import CoreLean.HolderCube
import CoreLean.ShortestExists
import CoreLean.WalkDomDiffGlue
import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal
import CoreLean.WilsonLoop.Core.L1Dist
import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
import CoreLean.WilsonLoop.Core.TranslatedTransports
import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# The curl of an average: interior oscillation and the boundary source

Two of the four terms of the curl part of the defect of the one-form operator
(`MultiscaleAverages.curlPart_eq`), on one step of the lattices `T^{(j)}`, `T^{(j+1)}`.

## Main statements

* `MultiscaleAverages.norm_Q2stepT_interiorPlaq_Q2step_sub_le`: at a plaquette `p` read by interior
  plaquettes only, `Q^{(2)ᵀ} 1 Q^{(2)} F - F` is at most the transported oscillation of `F` on the
  boxes which contain `p`.
* `RegularAverages.norm_uG_inv_mul_uG_sub_hol_le`: in the box of a plaquette, the transport through
  the centre and the holonomy of a shortest path differ by the curvature.
* `RegularAverages.norm_Ad_inv_uG_mul_uG_sub_le`: the same for the adjoint actions on the
  values of a function.
* `MultiscaleAverages.norm_Q2stepT_interiorPlaq_Q2step_sub_le_of_holder`: the first term from a
  bound of the differences along shortest paths, as the Hölder seminorm gives it.
* `MultiscaleAverages.exists_norm_QstepT_curlBoundary_le`: the boundary source is at most
  `C |a|⁻² sup ‖A‖`, the supremum over the `ℓ¹`-ball of radius `8L - 4`.
* `MultiscaleAverages.QstepT_curlBoundary_eq_zero`: it vanishes away from the boundary.

## Implementation notes

* In the axial gauge of the box of a plaquette, the transport through the centre is trivial and the
  bonds are within `(8h + 2) √N ω` of `1`. So the comparison with the holonomy of a path in the box
  needs no surface.
* The boundary source is estimated from the values of `Q(U)A`, without the gradient of `A`. The
  bound of the source in Supplement `prop:form-defect` has the gradient as a second term.

## References

Supplement `lem:curl-average`, `eq:two-form-average`, `prop:form-defect`. Core `lem:axial-box`,
`lem:block-holonomies`, `prop:relative-average`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open ConcretePairing PairConcrete Transports WilsonLoop LatticePaths RegularAverages
  RelativeAverage BlockHolonomies AverageHolo BlockPaths Blocks RetainedSmallField

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Shortest paths in a box -/

section Box

variable [NeZero n]

/-- A residue between two residues `y + v` and `y + w`, for the distance of `ℤ/n`, is `y + t` with
`t` between `v` and `w`, if `|v - w|` is small against `n`. -/
theorem Blocks.exists_eq_add_intCast_of_between {x p z y : ZMod n} {v w : ℤ} (hx : x = y + v)
    (hz : z = y + w) (hb : cd (x - p) + cd (p - z) = cd (x - z))
    (hn : 4 * (v - w).natAbs < n) : ∃ t : ℤ, p = y + t ∧ min v w ≤ t ∧ t ≤ max v w := by
  set δ := (p - x).valMinAbs
  have hδ : p - x = (δ : ZMod n) := (ZMod.coe_valMinAbs _).symm
  have hp : p = y + ((v + δ : ℤ) : ZMod n) := by
    rw [Int.cast_add, ← hδ, hx]
    ring
  have h₁ : cd (x - p) = δ.natAbs := cd_sub_comm x p
  have h₂ : cd (x - z) = (v - w).natAbs := by
    rw [show x - z = ((v - w : ℤ) : ZMod n) by rw [hx, hz]; push_cast; ring]
    exact cd_intCast_eq (by omega)
  have h₃ : cd (p - z) = (v + δ - w).natAbs := by
    rw [show p - z = ((v + δ - w : ℤ) : ZMod n) by rw [hp, hz]; push_cast; ring]
    exact cd_intCast_eq (by omega)
  exact ⟨v + δ, hp, by omega, by omega⟩

/-- **A shortest path between two sites of a box runs in the box**, if the sides of the box are
less than a quarter of the torus. For cubes see `Transports.shortest_in_cube`. -/
theorem Transports.IsShortest.mem_boxR {x z y : Site n} {lo hi : Fin 4 → ℤ} {K : ℕ}
    {γ : List (Bond n)} (hγ : IsShortest x z γ) (hK : ∀ σ, hi σ - lo σ ≤ K) (hn : 4 * K < n)
    (hx : x ∈ boxR y lo hi) (hz : z ∈ boxR y lo hi) :
    ∀ b ∈ γ, b.site ∈ boxR y lo hi ∧ b.plus ∈ boxR y lo hi := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hz
  have key (p : Site n) (hp : d1 (ofs y v) p + d1 p (ofs y w) = d1 (ofs y v) (ofs y w)) :
      p ∈ boxR y lo hi := by
    have h (σ : Fin 4) : ∃ t : ℤ, p σ = y σ + t ∧ min (v σ) (w σ) ≤ t ∧ t ≤ max (v σ) (w σ) := by
      refine exists_eq_add_intCast_of_between rfl rfl (coord_between hp σ) ?_
      have := hK σ
      have := hv σ
      have := hw σ
      omega
    choose t ht h₁ h₂ using h
    refine ⟨t, fun σ ↦ ?_, funext ht⟩
    have := hv σ
    have := hw σ
    have := h₁ σ
    have := h₂ σ
    omega
  intro b hb
  obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
  exact ⟨key _ h₁, key _ h₂⟩

variable {h : ℕ} {y : Site n} {μ ν : Fin 4}

/-- **The transport through the centre against the holonomy of a path in the box** (Supplement, the
curl part of `prop:form-defect`; Core, `lem:axial-box`): if the plaquettes of `U` in the box of a
plaquette are at most `ω`, then `U(τ_x)⁻¹ U(τ_z)`, with the axial paths `τ` from the centre, differs
from the holonomy of a path `γ` from `x` to `z` in the box by at most `|γ| (8h + 2) √N ω`. -/
theorem RegularAverages.norm_uG_inv_mul_uG_sub_hol_le_of_mem [NeZero N] (hn : 4 * h + 4 ≤ n)
    {U : Config N n} (hU : U.IsGaugeField) {ω : ℝ} (hω : 0 ≤ ω)
    (hP : PlaqBoundHS U (boxR y (loD h) (hiD h μ ν)) ω) {x : Site n} {γ : List (Bond n)}
    (hγ : Chain x γ)
    (hb : ∀ b ∈ γ, b.site ∈ boxR y (loD h) (hiD h μ ν) ∧ b.plus ∈ boxR y (loD h) (hiD h μ ν)) :
    ‖(((uG U y h x)⁻¹ * uG U y h (endpt x γ) : (Mat)ˣ) : Mat) - U.hol γ‖ ≤
      γ.length * ((8 * h + 2 : ℕ) * (Real.sqrt N * ω)) := by
  obtain ⟨W, hW, hW₁⟩ := exists_axialGauge hn hU hω hP
  set u := uG U y h
  have hu (z) : IsU (u z) := hol_isU hU _
  have hV : (U.gauge u).IsGaugeField := fun ρ z ↦ ((hu _).mul (hU ρ z)).mul (hu _).inv
  have hbond (b : Bond n) (hbγ : b ∈ γ) : ‖((U.gauge u).val b : Mat) - (1 : Config N n).val b‖ ≤
      (8 * h + 2 : ℕ) * (Real.sqrt N * ω) := by
    rw [Config.val_one, Units.val_one]
    refine Config.norm_val_sub_one_le (S := (· ∈ boxR y (loD h) (hiD h μ ν)))
      (fun σ w hw hw' ↦ ?_) (hb b hbγ)
    have h₁ : ‖(U.gauge u σ w : Mat) - 1‖ ≤ (8 * h + 2 : ℕ) * (Real.sqrt N * ω) := by
      rw [hW σ w hw hw']
      exact hW₁ σ w
    refine ⟨h₁, ?_⟩
    have := WilsonLoop.norm_inv_sub_inv_of_isU (hV σ w) (IsU.one (N := N))
    rw [_root_.inv_one, Units.val_one] at this
    exact this.trans_le h₁
  have h₁ := Config.norm_hol_sub_hol_le (U := 1) (U' := U.gauge u) (γ := γ)
    (fun b _ ↦ (val_isU (fun _ _ ↦ IsU.one) b).norm_le_one) (fun b _ ↦ (val_isU hV b).norm_le_one)
    hbond
  rw [Config.hol_one, hol_gauge U u γ x hγ] at h₁
  have e : ((u x * U.hol γ * (u (endpt x γ))⁻¹ : (Mat)ˣ) : Mat) - (1 : (Mat)ˣ) =
      u x * ((U.hol γ : Mat) - ((u x)⁻¹ * u (endpt x γ) : (Mat)ˣ)) *
        ((u (endpt x γ))⁻¹ : (Mat)ˣ) := by
    rw [mul_sub, sub_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel_left, mul_inv_cancel]
  rw [e, CStarRing.norm_mul_mem_unitary _ (hu _).inv, CStarRing.norm_mem_unitary_mul _ (hu _)] at h₁
  rwa [norm_sub_rev]

/-- **The transport through the centre against the holonomy of a shortest path** between two sites
of the box of a plaquette (Supplement, the curl part of `prop:form-defect`). -/
theorem RegularAverages.norm_uG_inv_mul_uG_sub_hol_le [NeZero N] (hn : 16 * h + 5 ≤ n)
    {U : Config N n} (hU : U.IsGaugeField) {ω : ℝ} (hω : 0 ≤ ω)
    (hP : PlaqBoundHS U (boxR y (loD h) (hiD h μ ν)) ω) {x z : Site n}
    (hx : x ∈ boxR y (loD h) (hiD h μ ν)) (hz : z ∈ boxR y (loD h) (hiD h μ ν))
    {γ : List (Bond n)} (hγ : IsShortest x z γ) :
    ‖(((uG U y h x)⁻¹ * uG U y h z : (Mat)ˣ) : Mat) - U.hol γ‖ ≤
      d1 x z * ((8 * h + 2 : ℕ) * (Real.sqrt N * ω)) := by
  have hK (σ : Fin 4) : hiD h μ ν σ - loD h σ ≤ (4 * h + 1 : ℕ) := by
    simp only [hiD, loD]
    split_ifs <;> push_cast <;> omega
  have := norm_uG_inv_mul_uG_sub_hol_le_of_mem (by omega) hU hω hP (isPath_chain hγ.1)
    (hγ.mem_boxR hK (by omega) hx hz)
  rwa [← pend_eq_endpt, hγ.2.1, hγ.2.2] at this

/-- **From differences along a shortest path to transported differences through the centre**
(Supplement, the curl part of `prop:form-defect`): at two sites of the box of a plaquette, the
transport `U(τ_x)⁻¹ U(τ_z)` costs `2 |x - z|₁ (8h + 2) √N ω ‖f(z)‖`. -/
theorem RegularAverages.norm_Ad_inv_uG_mul_uG_sub_le [NeZero N] (hn : 16 * h + 5 ≤ n)
    {U : Config N n} (hU : U.IsGaugeField) {ω : ℝ} (hω : 0 ≤ ω)
    (hP : PlaqBoundHS U (boxR y (loD h) (hiD h μ ν)) ω) {x z : Site n}
    (hx : x ∈ boxR y (loD h) (hiD h μ ν)) (hz : z ∈ boxR y (loD h) (hiD h μ ν))
    {γ : List (Bond n)} (hγ : IsShortest x z γ) {f : Form0 N n} {K : ℝ}
    (hf : ‖Ad (U.hol γ) (f z) - f x‖ ≤ K) :
    ‖Ad ((uG U y h x)⁻¹ * uG U y h z) (f z) - f x‖ ≤
      K + 2 * (d1 x z * ((8 * h + 2 : ℕ) * (Real.sqrt N * ω))) * ‖f z‖ := by
  have h₁ := norm_Ad_sub_Ad_le ((hol_isU hU _).inv.mul (hol_isU hU _)) (hol_isU hU γ) (f z)
    (W := (uG U y h x)⁻¹ * uG U y h z)
  have h₂ := norm_uG_inv_mul_uG_sub_hol_le hn hU hω hP hx hz hγ
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad (U.hol γ) (f z)) _).trans ?_
  rw [add_comm K]
  refine add_le_add (h₁.trans ?_) hf
  gcongr

end Box

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ### The interior oscillation -/

/-- **The interior oscillation** (Supplement, the first term of the curl part of
`prop:form-defect`): `Q^{(2)}(U)ᵀ Q^{(2)}(U)` is a mean with weights which sum to one
(`lem:curl-average`). So at a plaquette `p_{μν}(x)` which is read by interior plaquettes only,
`Q^{(2)ᵀ} 1 Q^{(2)} F - F` is at most the oscillation of `F` over the boxes which contain the
plaquette, with the transports through the centres of these boxes. -/
theorem norm_Q2stepT_interiorPlaq_Q2step_sub_le (hj : j < k) {U : Config N (nn h m k j)}
    (hU : U.IsGaugeField) {D : Set (Site (nn h m k (j + 1)))} {F : Form2 N (nn h m k j)}
    {μ ν : Fin 4} (hμν : μ ≠ ν) {x : Site (nn h m k j)} {K : ℝ}
    (hD : ∀ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x → PlaqIn D μ ν y)
    (hF : ∀ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x →
      ∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z →
        ‖Ad ((uG U (up h m k j y) h x)⁻¹ * uG U (up h m k j y) h z) (F μ ν z) - F μ ν x‖ ≤ K) :
    ‖(Q2stepT hj U (interiorPlaq D (Q2step h m k j U F)) - F) μ ν x‖ ≤ K := by
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Q2stepT, ← sum_product', ← Nat.cast_pow]
  refine norm_inv_smul_sum_sub_le (by positivity) (by simp [sq]) fun p hp ↦ ?_
  obtain ⟨hs, ht⟩ := mem_product.1 hp
  set w := x - p.1 • unit _ μ - p.2 • unit _ ν with hw
  set y := blockIndex hj w
  have hx : PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x := by
    obtain ⟨v, hv⟩ := exists_eq_ofs_blockIndex hj w
    have := plaqIn_translate (y₀ := up h m k j y) hμν (offP_inM h v) (mem_range.1 hs)
      (mem_range.1 ht)
    have e : w + p.1 • unit _ μ + p.2 • unit _ ν = x := by rw [hw]; abel
    rwa [← hv, e] at this
  have hu := hol_isU hU (stair (up h m k j y) (AxialReference.rep (up h m k j y) h x)
    [0, 1, 2, 3] 0)
  rw [← uG] at hu
  have e : Ad (uG U (up h m k j y) h x)⁻¹ (Q2step h m k j U F μ ν y) - F μ ν x =
      Ad (uG U (up h m k j y) h x)⁻¹
        (Q2step h m k j U F μ ν y - Ad (uG U (up h m k j y) h x) (F μ ν x)) := by
    rw [Ad_sub, Ad_inv_Ad]
  rw [interiorPlaq_apply_of_plaqIn _ (hD y hx), e, SupportCont.opNorm_Ad_unitary hu.inv,
    Q2step_apply]
  refine norm_inv_sq_smul_meanTransport_sub_le (Nat.succ_pos _) fun v i hi j' hj' ↦ ?_
  have hz := hF y hx _ (plaqIn_translate hμν (offP_inM h v) hi hj')
  rwa [← SupportCont.opNorm_Ad_unitary hu, Ad_sub, ← Ad_mul, mul_inv_cancel_left] at hz

/-- **The interior oscillation from the Hölder seminorm** (Supplement, the first term of the curl
part of `prop:form-defect`): let the plaquettes of `U` in the boxes which contain `p_{μν}(x)` be at
most `ω`. If `‖F‖ ≤ M` and the differences of `F` along the shortest paths from `x` are at most `H`
within the distance `2L`, then the first source is at most `H + 16 L (8h + 2) √N ω M`. The length of
these paths is at most `8L` (`Blocks.d1_le_four_dinf`). -/
theorem norm_Q2stepT_interiorPlaq_Q2step_sub_le_of_holder [NeZero N] (hj : j < k)
    (hn : 16 * h + 5 ≤ nn h m k j) {U : Config N (nn h m k j)} (hU : U.IsGaugeField)
    {D : Set (Site (nn h m k (j + 1)))} {F : Form2 N (nn h m k j)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    {x : Site (nn h m k j)} {ω M H : ℝ} (hω : 0 ≤ ω) (hH : 0 ≤ H)
    (hD : ∀ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x → PlaqIn D μ ν y)
    (hP : ∀ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x →
      PlaqBoundHS U (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω)
    (hF : ∀ z, dinf z x ≤ 2 * (2 * h + 1) → ‖F μ ν z‖ ≤ M)
    (hFH : ∀ z, x ≠ z → dinf z x ≤ 2 * (2 * h + 1) → ∀ γ, IsShortest x z γ →
      ‖Ad (U.hol γ) (F μ ν z) - F μ ν x‖ ≤ H) :
    ‖(Q2stepT hj U (interiorPlaq D (Q2step h m k j U F)) - F) μ ν x‖ ≤
      H + 16 * (2 * h + 1 : ℕ) * (8 * h + 2 : ℕ) * Real.sqrt N * ω * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF x (by simp))
  refine norm_Q2stepT_interiorPlaq_Q2step_sub_le hj hU hμν hD fun y hy z hz ↦ ?_
  have hd := dinf_le_of_mem_plaqBox hz.1 hy.1
  rcases eq_or_ne x z with rfl | hne
  · rw [inv_mul_cancel, Ad_one, sub_self, norm_zero]
    positivity
  obtain ⟨γ, hγ⟩ := exists_shortest x z
  refine (norm_Ad_inv_uG_mul_uG_sub_le hn hU hω (hP y hy) hy.1 hz.1 hγ
    (hFH z hne hd γ hγ)).trans (add_le_add_right ?_ _)
  have h₁ : (d1 x z : ℝ) ≤ 8 * (2 * h + 1 : ℕ) := by
    have := d1_le_four_dinf x z
    rw [dinf_comm] at this
    exact_mod_cast this.trans (by omega)
  calc _ ≤ 2 * (8 * (2 * h + 1 : ℕ) * ((8 * h + 2 : ℕ) * (Real.sqrt N * ω))) * M := by
        gcongr
        exact hF z hd
    _ = _ := by ring

/-! ### The average and its transpose at a field with small plaquettes -/

/-- **The average of one step is bounded** (Core, `prop:relative-average`(vi), at a gauge field with
small plaquettes). There are numbers `c > 0` and `C`, which depend on `N` and `h` only: if the
plaquettes of `U` in the box of the bond `(y, κ)` are at most `ω ≤ c` and `‖A‖ ≤ M` on the bonds of
this box, then `‖(Q(U)A)(y, κ)‖ ≤ C M`. -/
theorem exists_norm_Qstep_apply_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)}, U.IsGaugeField → ∀ {A : Form1 N (nn h m k j)} {κ : Fin 4}
        {y : Site (nn h m k (j + 1))} {ω M : ℝ}, 0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS U (boxR (up h m k j y) (loD h) (hiD h κ κ)) ω →
      (∀ ρ z, BoxBond (up h m k j y) h κ ρ z → ‖A ρ z‖ ≤ M) →
      ‖Qstep h m k j U A κ y‖ ≤ C * M := by
  obtain ⟨c₁, C, hc₁, hC, hQ⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  obtain ⟨c, hc, hω'⟩ := exists_axialGauge_threshold N h hc₁
  refine ⟨c, 1 + C * c₁, hc, by positivity, ?_⟩
  intro m k j hn U hU A κ y ω M hω hωc hM hP hA
  obtain ⟨h₁, h₂⟩ := hω' ω hω hωc
  have hbox {ρ z} (hz : z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ))
      (hz' : z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h κ κ)) :
      BoxBond (up h m k j y) h κ ρ z :=
    ⟨bm_or_bp_of_mem_boxR (by omega) hz, bm_or_bp_of_mem_boxR (by omega) hz'⟩
  obtain ⟨W, B, hW, hW₁, hB, hB₁⟩ := exists_axialGauge_form hn hU hω hP hM
    (fun ρ ↦ {z | BoxBond (up h m k j y) h κ ρ z}) fun ρ z hz ↦ hA ρ z hz
  have e : Qstep h m k j W B κ y = Ad (uG U (up h m k j y) h (up h m k j y))
      (Qstep h m k j U A κ y) :=
    Qlin_eq_of_gauge (by omega) hU (fun z ↦ hol_isU hU _) h₂ hP hW (regB_subset_boxR _ κ)
      (regB_cPlus_subset_boxR _ κ) fun ρ z hz hz' ↦ hB ρ z (hbox hz hz')
  rw [uG_base U hn, Ad_one] at e
  rw [← e]
  calc _ ≤ ‖Qstep h m k j 1 B κ y‖ + ‖Qstep h m k j W B κ y - Qstep h m k j 1 B κ y‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ M + C * c₁ * M := by
        refine add_le_add (norm_Qstep_one_apply_le hB₁ κ y) ((hQ hn h₁ hM hW₁ hB₁ κ y).trans ?_)
        gcongr
    _ = _ := by ring

/-- **The transpose of the average is bounded** (the duality of the proof of Supplement,
`lem:average-square`). There are numbers `c > 0` and `C`, which depend on `N` and `h` only: if, for
the coarse bonds whose boxes contain the bond `(s, μ)`, the plaquettes of `U` in the box are at most
`ω ≤ c` and `‖Z‖ ≤ M`, then `‖(Q(U)ᵀZ)(s, μ)‖ ≤ C M`. -/
theorem exists_norm_QstepT_apply_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)}, U.IsGaugeField → ∀ {Z : Form1 N (nn h m k (j + 1))}
        {μ : Fin 4} {s : Site (nn h m k j)} {ω M : ℝ}, 0 ≤ ω → ω ≤ c → 0 ≤ M →
      (∀ κ y, BoxBond (up h m k j y) h κ μ s →
        PlaqBoundHS U (boxR (up h m k j y) (loD h) (hiD h κ κ)) ω ∧ ‖Z κ y‖ ≤ M) →
      ‖QstepT h m k j U Z μ s‖ ≤ C * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_Qstep_apply_le N h
  refine ⟨c, 1 + N * ((2 * h + 1 : ℕ) ^ 4 * (8 * (C + 1))), hc, by positivity, ?_⟩
  intro m k j hj hn U hU Z μ s ω M hω hωc hM hZ
  have h₁ : ‖QstepT h m k j 1 Z μ s‖ ≤ M := by
    rw [QstepT_one_apply hj]
    exact norm_inv_smul_sum_le (Nat.succ_pos _) (card_range _) fun t ht ↦
      (hZ _ _ (boxBond_blockIndex_sub hj μ s (mem_range.1 ht))).2
  have h₂ := norm_QstepT_sub_QstepT_one_le hj (V := U) (μ := μ) (s := s) (ε := C + 1)
    (by positivity) hM (fun κ y hb X ↦ ?_) fun κ y hb ↦ (hZ κ y hb).2
  · exact (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hX (ρ z) := norm_single1_apply_le μ s X ρ z
  exact (norm_sub_le _ _).trans ((add_le_add
    (hQ hn hU hω hωc (norm_nonneg X) (hZ κ y hb).1 fun ρ z _ ↦ hX ρ z)
    (norm_Qstep_one_apply_le hX κ y)).trans_eq (by ring))

/-! ### The boundary source -/

/-- A site of the box of a bond lies within the `ℓ¹`-distance `6h + 1` of the centre of the first
block. For the `ℓ^∞`-distance see `dinf_le_of_inBoxB_up`. -/
theorem d1_le_of_inBoxB [NeZero n] {y z : Site n} {κ : Fin 4}
    (hz : AxialReference.Bm y h z ∨ AxialReference.Bp y h κ z) : d1 z y ≤ 6 * h + 1 := by
  obtain ⟨v, hv, rfl⟩ : z ∈ boxR y (loD h) (hiD h κ κ) :=
    mem_of_inBox (regB_subset_boxR y κ) (regB_cPlus_subset_boxR y κ) hz
  have hσ (σ : Fin 4) : cd (ofs y v σ - y σ) ≤ h + if σ = κ then 2 * h + 1 else 0 := by
    rw [ofs, Pi.add_apply, add_sub_cancel_left]
    refine (cd_intCast_le _).trans ?_
    have := hv σ
    simp only [loD, hiD, or_self] at this
    split_ifs at this ⊢ <;> omega
  refine (sum_le_sum fun σ _ ↦ hσ σ).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq' univ κ,
    ite_eq_left (mem_univ κ), smul_eq_mul]
  ring

/-- The plaquettes in the directions `ν, κ` which contain the bond `(y, κ)` have their corners
within the `ℓ¹`-distance `2` of `y`. -/
theorem plaqIn_d1_le_two [NeZero n] (y : Site n) (ν κ : Fin 4) :
    PlaqIn {z | d1 z y ≤ 2} ν κ y ∧ PlaqIn {z | d1 z y ≤ 2} ν κ (y - unit n ν) := by
  have hunit (z : Site n) (ρ : Fin 4) : d1 (z + unit n ρ) z ≤ 1 := by
    rw [d1_comm]
    exact WalkLocal.d1_add_unit_le z ρ
  have hsub : d1 (y - unit n ν) y ≤ 1 := by
    rw [d1_comm]
    exact WalkLocal.d1_sub_unit_le y ν
  have hstep {z : Site n} (hz : d1 z y ≤ 1) (ρ : Fin 4) : d1 (z + unit n ρ) y ≤ 2 :=
    (d1_triangle _ z y).trans (add_le_add (hunit z ρ) hz)
  have h₀ : d1 y y ≤ 1 := (d1_self y).trans_le zero_le_one
  exact ⟨⟨h₀.trans one_le_two, hstep h₀ ν, hstep h₀ κ, hstep (hunit y ν) κ⟩,
    hsub.trans one_le_two, hstep hsub ν, hstep hsub κ,
    (sub_add_cancel y (unit n ν)).symm ▸ hstep h₀ κ⟩

/-- The curl at a plaquette whose two transports are unitary is at most `4 |b|⁻¹` times a bound of
the form on its bonds. -/
theorem norm_D1_apply_le_of_isU {b : ℂ} {W : Config N n} {B : Form1 N n} {μ ν : Fin 4} {x : Site n}
    {R : ℝ} (hμ : IsU (W μ x)) (hν : IsU (W ν x)) (h₁ : ‖B μ x‖ ≤ R) (h₂ : ‖B ν x‖ ≤ R)
    (h₃ : ‖B ν (x + unit n μ)‖ ≤ R) (h₄ : ‖B μ (x + unit n ν)‖ ≤ R) :
    ‖D1 b W B μ ν x‖ ≤ ‖b‖⁻¹ * (4 * R) := by
  have key {ρ : Fin 4} (hρ : IsU (W ρ x)) {X Y : Mat} (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) :
      ‖b⁻¹ • (Ad (W ρ x) X - Y)‖ ≤ ‖b‖⁻¹ * (R + R) := by
    rw [norm_smul, norm_inv]
    gcongr
    refine norm_sub_le_of_le ?_ hY
    rwa [SupportCont.opNorm_Ad_unitary hρ]
  refine (norm_sub_le_of_le (key hμ h₃ h₂) (key hν h₄ h₁)).trans_eq (by ring)

variable (a : ℂ) (U : Config N (nn h m k j)) (W : Config N (nn h m k (j + 1)))
  (D : Set (Site (nn h m k (j + 1)))) (A : Form1 N (nn h m k j))

local notation "b" => a * (2 * h + 1 : ℕ)
local notation "QA" => Form1.restrictOn (· ∈ D) (Qstep h m k j U A)
local notation "cut" => D1 b W QA - interiorPlaq D (D1 b W (Qstep h m k j U A))

private theorem cut_apply_of_plaqIn {μ ν : Fin 4} {y : Site (nn h m k (j + 1))}
    (hy : PlaqIn D μ ν y) : (cut) μ ν y = 0 := by
  rw [← interiorPlaq_D1_restrictOn, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    interiorPlaq_apply_of_plaqIn _ hy, sub_self]

private theorem norm_cut_apply_le (μ ν : Fin 4) (y : Site (nn h m k (j + 1))) :
    ‖(cut) μ ν y‖ ≤ ‖D1 b W QA μ ν y‖ := by
  by_cases hy : PlaqIn D μ ν y
  · rw [cut_apply_of_plaqIn a U W D A hy, norm_zero]
    exact norm_nonneg _
  · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, interiorPlaq_apply_of_not_plaqIn _ hy, sub_zero]

/-- **The boundary source vanishes at a bond of interior plaquettes** (Supplement
`prop:form-defect`): the plaquettes which count have a corner outside `D`. -/
theorem curlBoundary_eq_zero_of_plaqIn {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    (hy : ∀ ν, ν ≠ κ → PlaqIn D ν κ y ∧ PlaqIn D ν κ (y - unit _ ν)) :
    curlBoundary a U W D A κ y = 0 := by
  have h₀ : Ds2 b W (cut) κ y = 0 := by
    rw [Ds2]
    refine sum_eq_zero fun ν _ ↦ ?_
    split_ifs with hν
    · rw [Dbw, cut_apply_of_plaqIn a U W D A (hy ν hν).1,
        cut_apply_of_plaqIn a U W D A (hy ν hν).2, BlockAverageTransports.Ad_zero, sub_zero,
        smul_zero]
    · rfl
  rw [curlBoundary, Form1.restrictOn_apply]
  exact Set.indicator_apply_eq_zero.2 fun _ ↦ h₀

variable {a U W D A}

/-- **The boundary source on the coarse lattice** (Supplement `prop:form-defect`, the source `σ″`):
if, at the bonds from the sites within the `ℓ¹`-distance `2` of `y`, `W` is unitary and
`‖Q(U)A‖ ≤ R`, the source at `(y, κ)` is at most `24 |La|⁻² R`. -/
theorem norm_curlBoundary_apply_le {κ : Fin 4} {y : Site (nn h m k (j + 1))} {R : ℝ}
    (hW : ∀ z, d1 z y ≤ 2 → ∀ ρ, IsU (W ρ z))
    (hR : ∀ z, d1 z y ≤ 2 → ∀ ρ, ‖Qstep h m k j U A ρ z‖ ≤ R) :
    ‖curlBoundary a U W D A κ y‖ ≤ 24 * ‖b‖⁻¹ ^ 2 * R := by
  have hQ (z) (hz : d1 z y ≤ 2) (ρ : Fin 4) : ‖(QA) ρ z‖ ≤ R := by
    rw [Form1.restrictOn_apply]
    exact (norm_indicator_le_norm_self _ _).trans (hR z hz ρ)
  have hcut {ν : Fin 4} {z} (hz : PlaqIn {z | d1 z y ≤ 2} ν κ z) :
      ‖(cut) ν κ z‖ ≤ ‖b‖⁻¹ * (4 * R) :=
    (norm_cut_apply_le a U W D A ν κ z).trans (norm_D1_apply_le_of_isU (hW z hz.1 ν) (hW z hz.1 κ)
      (hQ z hz.1 ν) (hQ z hz.1 κ) (hQ _ hz.2.1 κ) (hQ _ hz.2.2.1 ν))
  have hDs : ‖Ds2 b W (cut) κ y‖ ≤ 3 * (‖b‖⁻¹ * (‖b‖⁻¹ * (4 * R) + ‖b‖⁻¹ * (4 * R))) := by
    refine norm_Ds2_le_three_mul fun ν hν ↦ ?_
    obtain ⟨h₁, h₂⟩ := plaqIn_d1_le_two y ν κ
    have hu : IsU (W.val ⟨y, ν, false⟩) := by
      simpa only [Config.val, Bool.false_eq_true, ↓reduceIte] using (hW _ h₂.1 ν).inv
    rw [Dbw, norm_smul, norm_inv]
    gcongr
    refine norm_sub_le_of_le ?_ (hcut h₁)
    rw [SupportCont.opNorm_Ad_unitary hu]
    exact hcut h₂
  rw [curlBoundary, Form1.restrictOn_apply]
  exact (norm_indicator_le_norm_self _ _).trans (hDs.trans_eq (by ring))

/-- The coarse sites next to a bond which reads the fine bond `(s, μ)` lie near `s`. -/
private theorem d1_up_le_of_boxBond (hj : j < k) {κ μ : Fin 4} {y z : Site (nn h m k (j + 1))}
    {s : Site (nn h m k j)} (hb : BoxBond (up h m k j y) h κ μ s) (hz : d1 z y ≤ 2) :
    d1 (up h m k j z) s ≤ 10 * h + 3 := by
  have h₁ := d1_triangle (up h m k j z) (up h m k j y) s
  have h₂ := d1_le_of_inBoxB hb.1
  have h₃ := d1_up_add hj z y 0
  have h₄ := Nat.mul_le_mul_left (2 * h + 1) hz
  rw [d1_comm] at h₂
  rw [add_zero, add_zero] at h₃
  omega

/-- **The boundary source vanishes away from the boundary** (Supplement `prop:form-defect`, where
the boundary plaquettes lie in the shell `0`): `Q(U)ᵀσ″` is zero at a bond `(s, μ)` if the blocks
with the centre within the `ℓ¹`-distance `8L - 4` of `s` belong to `D`. -/
theorem QstepT_curlBoundary_eq_zero (hj : j < k) {μ : Fin 4} {s : Site (nn h m k j)}
    (hD : ∀ y, d1 (up h m k j y) s + 4 ≤ 8 * (2 * h + 1) → y ∈ D) :
    QstepT h m k j U (curlBoundary a U W D A) μ s = 0 := by
  have h₀ := QstepT_apply_congr hj U (Z := curlBoundary a U W D A) (Z' := 0) (μ := μ) (s := s)
    fun κ y hb ↦ curlBoundary_eq_zero_of_plaqIn a U W D A fun ν hν ↦ by
      have hsub : {z | d1 z y ≤ 2} ⊆ D := fun z hz ↦
        hD z (by have := d1_up_le_of_boxBond hj hb hz; omega)
      exact (plaqIn_d1_le_two y ν κ).imp (·.mono hsub) (·.mono hsub)
  rw [h₀, map_zero, Pi.zero_apply, Pi.zero_apply]

/-- **The boundary source** (Supplement, the last term of the curl part of `prop:form-defect`).
There are numbers `c > 0` and `C`, which depend on `N` and `L = 2h + 1` only, with the following
property. Let `(s, μ)` be a bond of `T^{(j)}`, of the spacing `a`. Suppose that `‖A‖ ≤ M` at the
bonds from the sites within the `ℓ¹`-distance `8L - 4` of `s`, and that at the coarse bonds from the
sites whose centres lie within this distance the plaquettes of `U` in the box are at most `ω ≤ c`
and `W` is the average `M(U)`. Then `‖(Q(U)ᵀσ″)(s, μ)‖ ≤ C |a|⁻² M`. These sites lie within the
weighted distance `8L` of the block of `s` (`SequenceOperators.mem_shellSites_of_d1`). The bound of
the source has also a term with the gradient of `A`, which is not needed. -/
theorem exists_norm_QstepT_curlBoundary_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)}, U.IsGaugeField → ∀ {W : Config N (nn h m k (j + 1))}
        (D : Set (Site (nn h m k (j + 1)))) {A : Form1 N (nn h m k j)} (μ : Fin 4)
        (s : Site (nn h m k j)) (a : ℂ) {ω M : ℝ}, 0 ≤ ω → ω ≤ c →
      (∀ ρ z, d1 z s + 4 ≤ 8 * (2 * h + 1) → ‖A ρ z‖ ≤ M) →
      (∀ y, d1 (up h m k j y) s + 4 ≤ 8 * (2 * h + 1) → ∀ κ,
        PlaqBoundHS U (boxR (up h m k j y) (loD h) (hiD h κ κ)) ω ∧
          W κ y = avgM U (up h m k j y) κ h) →
      ‖QstepT h m k j U (curlBoundary a U W D A) μ s‖ ≤ C * ‖a‖⁻¹ ^ 2 * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hQ⟩ := exists_norm_Qstep_apply_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, hQT⟩ := exists_norm_QstepT_apply_le N h
  obtain ⟨c₃, hc₃, hω'⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨min c₁ (min c₂ c₃), C₂ * (24 * C₁), by positivity, by positivity, ?_⟩
  intro m k j hj hn U hU W D A μ s a ω M hω hωc hA hW
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA μ s (by rw [d1_self]; omega))
  simp only [le_min_iff] at hωc
  obtain ⟨hω₁, hω₂, hω₃⟩ := hωc
  have hsmall := (hω' ω hω hω₃).2
  have hU' (y) (hy : d1 (up h m k j y) s + 4 ≤ 8 * (2 * h + 1)) (κ) : IsU (W κ y) := by
    obtain ⟨hP, e⟩ := hW y hy κ
    rw [e]
    refine avgM_mem_unitaryGroup hU (loopsGood_of_plaqBoundHS hU (hP.mono (Set.union_subset
      (regB_subset_boxR _ κ) (regB_cPlus_subset_boxR _ κ)) le_rfl) ?_)
    linarith
  have hsource (κ y) (hb : BoxBond (up h m k j y) h κ μ s) :
      ‖curlBoundary a U W D A κ y‖ ≤ 24 * ‖a‖⁻¹ ^ 2 * (C₁ * M) := by
    have hnear {z} (hz : d1 z y ≤ 2) : d1 (up h m k j z) s + 4 ≤ 8 * (2 * h + 1) := by
      have := d1_up_le_of_boxBond hj hb hz
      omega
    refine (norm_curlBoundary_apply_le (R := C₁ * M) (fun z hz ρ ↦
      hU' z (hnear hz) ρ) fun z hz ρ ↦ ?_).trans ?_
    · refine hQ hn hU hω hω₁ hM (hW z (hnear hz) ρ).1 fun σ w hw ↦ hA σ w ?_
      have h₁ := d1_triangle w (up h m k j z) s
      have h₂ := d1_le_of_inBoxB hw.1
      have h₃ := d1_up_le_of_boxBond hj hb hz
      omega
    · have hL : ‖a * ((2 * h + 1 : ℕ) : ℂ)‖⁻¹ ≤ ‖a‖⁻¹ := by
        rw [norm_mul, Complex.norm_natCast, mul_inv]
        exact mul_le_of_le_one_right (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos (2 * h)))
      gcongr
  refine (hQT hj hn hU hω hω₂ (by positivity) fun κ y hb ↦
    ⟨(hW y ?_ κ).1, hsource κ y hb⟩).trans_eq (by ring)
  have := d1_up_le_of_boxBond hj hb ((d1_self y).trans_le zero_le_two)
  omega

end MultiscaleAverages

end CoreLean
