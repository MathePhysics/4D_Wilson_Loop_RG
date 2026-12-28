module

public import CoreLean.WilsonLoop.Core.LayerDistance
public import CoreLean.WilsonLoop.Core.StepPlaquettes

/-!
# The plaquettes of a background outside a region in which the sequence is changed — the comparison

The Core's `lem:join-plaquettes` bounds the change of the plaquettes of a background outside a
region `𝒵` in which an operation changes the sequence of domains: away from `𝒵`, the old and the
new configuration `U`, `Û` are critical for one sequence `{Ω^𝖸_i}`, their data differ only on a
set `S₂` of bonds near the boundary of `𝖸` (the closure of the complement of `𝒵^{∼-1}`), by at most
`C_s σ` (`cor:axial-straight`). For a plaquette `p` of the layers `j` and `j + 1` away from the
collar `𝖪` of `𝖸`, the block centre of each corner has a weighted distance of at least
`27 M_c max {|i₀ - j| - 2, 0} + D/2` from the ends of these bonds.  Then

`(a_j/a_0)² |Û(∂p) - 1| ≤ (a_j/a_0)² |U(∂p) - 1| + C₃₅ e^{-¼ δ₂ D} L^{-16 max {|i₀-j|-2, 0}} σ`,

`C₃₅ = 2 C_p C_c C_s` (`eq:join-plaquettes`).

This file gives the Core's level set argument on the torus and the comparison
(`lem:two-minimisers`(ii)) for a given lower bound on the distance. For a block of operations,
`DomainSeq.le_siteDist_joinSeq_of_collarIn` in `Core/JoinPlaquettesBlock.lean` supplies the bound
on the lattice. Only sites where a path leaves the interior need to lie in the top layer.

## Main statements

* `wdist_ge_layers_add_collar`: a path from a point of the layer `j` with `φ ≥ r` to a point with
  `φ ≤ r₀`, for a `1`-Lipschitz function `φ` whose sublevel set `{φ ≤ r}` lies outside
  `Ω_{i₀+1}` and whose level set `{φ = r}` lies in `Ω_{i₀}`, has a weighted length of at least
  `RM max {|j - i₀| - 1, 0} + (r - r₀)/a_{i₀}` (Core, the proof of `lem:join-plaquettes`, "The
  comparison", with `φ` the distance to the complement of `𝖸`).
* `DomainSeq.layers_add_collar_le_siteDist_of_band` gives the corresponding lower bound on
  the lattice when a band around the level surface lies in `Ω_{i₀}`.
* `Scales.infDist_toTorus_le`: a point of the cell of a fine site `x` is within `|x - y|_∞ a₀` of
  the cells of a set containing `y`.
* `MinimiserConstants.TwoMinimisersComparison.joinPlaquettes_of_le_siteDist`: `eq:join-plaquettes`
  for two critical configurations of one sequence whose data differ on a set of bonds by at most
  `C_s σ`, at a weighted distance of at least `27 M_c m + D/2` from a plaquette.

## References

* Core, `lem:join-plaquettes`, `lem:two-minimisers`, `lem:distance`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {p : ℝ}

/-- **The weighted distance through the layers and across a collar** (Core, the proof of
`lem:join-plaquettes`, "The comparison"): let `φ` be a `1`-Lipschitz function on the torus whose
sublevel set `{φ ≤ r}` lies outside `Ω_{i₀+1}` and whose level set `{φ = r}` lies in `Ω_{i₀}`, in
the layer `i₀`.  A path from a point `y` of the layer `j` with `φ(y) ≥ r` to a point `z` with
`φ(z) ≤ r₀` reaches the level `r` a last time, at a point of the layer `i₀`, after a weighted length
of at least `RM max {|j - i₀| - 1, 0}` (`lem:distance`(ii)), and then runs where `φ < r`, in the
layers up to `i₀`, over a length of at least `r - r₀` (`wdist_ge_add_div_of_lipschitzWith`).  In the
Core, `φ` is the `ℓ^∞`-distance to the complement of `𝖸`, `r = D a_{i₀}` and the sublevel set is
the collar `𝖪` with the complement of `𝖸`. -/
theorem wdist_ge_layers_add_collar (D : DomainData p) {R M : ℝ}
    (hsep : ∀ i, 1 ≤ i → i < D.k → ∀ x ∉ D.Ω i, ∀ y ∈ D.Ω (i + 1), R * M * D.a i ≤ dist x y)
    {φ : Tor p → ℝ} (hφ : LipschitzWith 1 φ) {i₀ j : ℕ} {r r₀ : ℝ}
    (hr₀ : r₀ ≤ r) (hlow : ∀ w, φ w ≤ r → w ∉ D.Ω (i₀ + 1)) (hlev : ∀ w, φ w = r → w ∈ D.Ω i₀)
    {y z : Tor p} (hy : y ∈ D.Ω j) (hy' : y ∉ D.Ω (j + 1)) (hyr : r ≤ φ y) (hz : φ z ≤ r₀) :
    ENNReal.ofReal (R * M * max (|(j : ℝ) - i₀| - 1) 0 + (r - r₀) / D.a i₀) ≤ wdist D y z := by
  refine wdist_ge_add_div_of_lipschitzWith D hφ hr₀ hyr hz
    (fun w hw ↦ ?_) fun w hw _ ↦ wdist_ge_layers D hsep hy hy' (hlev w hw) (hlow w hw.le)
  by_contra h
  exact hlow w hw.le (D.Ω_anti (Nat.succ_le_of_lt (not_le.1 h)) (D.mem_scale w).1)

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace Scales

open Lattices

variable {S : Scales}

/-- **A point of the cell of a site is within `|x - y|_∞ a₀` of the cells of a set containing
`y`**: for `w ∈ Δ₀(x)` and `y ∈ A`, the distance from `w` to the closed union of the cells of `A`
is at most `|x - y|_∞ a₀` (the cell `Δ₀(x)` has the diameter `a₀`, and its closest point to
`Δ₀(y)` is at the distance `(|x - y|_∞ - 1) a₀`, `exists_mem_Δ_dist_le`). -/
theorem infDist_toTorus_le {x y : Site S.size} {A : Finset (Site S.size)} (hy : y ∈ A)
    {w : Tor (ellT S.L S.mT)} (hw : w ∈ Δ S.L S.k S.mT 0 (S.emb x)) :
    Metric.infDist w (S.toTorus A) ≤ Blocks.dinf x y * eta S.L S.k := by
  have hη : 0 < eta S.L S.k := eta_pos S.L_pos
  rcases eq_or_ne x y with rfl | hxy
  · rw [Metric.infDist_zero_of_mem (mem_toTorus.2 ⟨x, hy, hw⟩)]
    positivity
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_mem_Δ_dist_le hxy
  have hc {u : Tor (ellT S.L S.mT)} (hu : u ∈ Δ S.L S.k S.mT 0 (S.emb x)) :
      ‖u - S.emb x‖ ≤ eta S.L S.k / 2 := by
    rwa [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hu
  have hwp : dist w p ≤ eta S.L S.k := by
    rw [dist_eq_norm, show w - p = (w - S.emb x) - (p - S.emb x) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hc hw, hc hp])
  calc Metric.infDist w (S.toTorus A) ≤ dist w q :=
        Metric.infDist_le_dist_of_mem (mem_toTorus.2 ⟨y, hy, hq⟩)
    _ ≤ dist w p + dist p q := dist_triangle _ _ _
    _ ≤ eta S.L S.k + ((Blocks.dinf x y : ℝ) - 1) * eta S.L S.k := add_le_add hwp hpq
    _ = _ := by ring

end Scales

namespace DomainSeq

open Lattices Scales

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The weighted distance of a sequence through the layers and across the collar of a set of
sites** (Core, the proof of `lem:join-plaquettes`, "The comparison", on the fine lattice): let `𝖸`
be a set of fine sites with a nonempty complement, `ρ₀ ≤ ρ`, and let the sites at an
`ℓ^∞`-distance of at most `ρ + 1` from `𝖸ᶜ` (in the units `a₀`, `DistGE`) lie outside `Ω_{i₀+1}`
and those straddling the distance `ρ` in `Ω_{i₀}`.  Then the weighted distance from a site `x` at
a distance of at least `ρ + 1` from `𝖸ᶜ` to a site `z` within the distance `ρ₀` of a site of `𝖸ᶜ`
is at least `R M max {|j(x) - i₀| - 1, 0} + (ρ - ρ₀) / L^{i₀}`: the part `(ρ - ρ₀) a₀` of the path
across the collar has the weight at least `a_{i₀}⁻¹` (`wdist_ge_layers_add_collar`, with `φ` the
distance to the closed cells of `𝖸ᶜ`).  In the Core, `ρ a₀ = D a_{i₀}` and `ρ₀ a₀ = (4 M_c + 1)
a_{i₀}`, which give `D - 4 M_c - 1`. -/
theorem layers_add_collar_le_siteDist_of_band {Y : Finset (Site S.size)} (hY : Yᶜ.Nonempty)
    {i₀ ρ ρ₀ : ℕ} (hρ₀ : ρ₀ ≤ ρ) (hlow : DistGE (ρ + 1) Yᶜ (D.Ω (i₀ + 1)))
    (hlev : ∀ w, DistGE (ρ - 1) Yᶜ {w} → ¬DistGE (ρ + 1) Yᶜ {w} → w ∈ D.Ω i₀)
    {x z : Site S.size}
    (hx : DistGE ρ Yᶜ {x}) (hz : ∃ y ∉ Y, Blocks.dinf z y ≤ ρ₀) :
    (R : ℝ) * (S.L : ℝ) ^ e * max (|(D.toDomSeq.sc x : ℝ) - i₀| - 1) 0 +
      ((ρ : ℝ) - ρ₀) / (S.L : ℝ) ^ i₀ ≤ D.siteDist x z := by
  set C := D.toSeqDom.toContSeq
  set T := S.toTorus Yᶜ
  set η := eta S.L S.k with hη
  have hη0 : 0 < η := eta_pos S.L_pos
  have hT : T.Nonempty := let ⟨y, hy⟩ := hY; ⟨S.emb y, emb_mem_toTorus.2 hy⟩
  -- the domains of the sequence on the torus are the closed unions of the cells of its domains
  have hΩ (j : ℕ) (w : Tor (ellT S.L S.mT)) : w ∈ C.D.Ω j ↔ w ∈ S.toTorus (D.Ω j) := by
    change w ∈ D.toSeqDom.toContSeq.Ω j ↔ _
    rw [D.toSeqDom.toContSeq_Ω]
    rfl
  -- a point of the cells of a set of sites at the distance `d` from `𝖸ᶜ` is at the distance `d a₀`
  have hfar {A : Finset (Site S.size)} {d : ℕ} (h : DistGE d Yᶜ A) {w} (hw : w ∈ S.toTorus A) :
      d * η ≤ Metric.infDist w T :=
    (Metric.le_infDist hT).2 fun z hz ↦ by
      rw [dist_comm]; exact le_dist_of_distGE h hz hw
  have key := wdist_ge_layers_add_collar C.D (R := C.RM) (M := 1) C.sep
    (Metric.lipschitz_infDist_pt T) (i₀ := i₀) (j := D.toDomSeq.sc x) (r := ρ * η)
    (r₀ := ρ₀ * η) (by gcongr) (fun w hw hw' ↦ ?_) (fun w hw ↦ ?_) (z := S.emb z) ?_
    (D.emb_notMem_toContSeq_Ω x) ?_ ?_
  · rw [siteDist_eq_toReal_wdist]
    refine (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 (le_trans (le_of_eq ?_) key)
    have ha : C.D.a i₀ = (S.L : ℝ) ^ i₀ * η :=
      (D.toSeqDom.sp_eq_aa i₀).symm.trans ((sp_eq_natCast_mul_eta _ _ _).trans (by push_cast; rfl))
    rw [mul_one, D.toContSeq_RM, ha, ← sub_mul, mul_div_mul_right _ _ hη0.ne']
  · -- the sublevel set misses `Ω_{i₀+1}`
    have := hfar hlow ((hΩ _ w).1 hw')
    push_cast at this
    linarith
  · -- the level set lies in `Ω_{i₀}`
    obtain ⟨x', -, hwx'⟩ := mem_toTorus.1 (S.toTorus_univ.symm ▸ Set.mem_univ w :
      w ∈ S.toTorus Finset.univ)
    have hnear : ¬DistGE (ρ + 1) Yᶜ {x'} := by
      intro hf
      have := hfar hf (mem_toTorus.2 ⟨x', Finset.mem_singleton_self _, hwx'⟩)
      push_cast at this
      linarith
    have hx' : x' ∈ D.Ω i₀ := hlev x' (fun y hy w' hw' ↦ by
      rw [Finset.mem_singleton] at hw'
      subst hw'
      refine Nat.sub_le_sub_right ?_ 1
      have h := hw.symm.trans_le (infDist_toTorus_le hy hwx')
      rw [Blocks.dinf_comm] at h
      exact_mod_cast le_of_mul_le_mul_right h hη0) hnear
    exact (hΩ _ w).2 (mem_toTorus.2 ⟨x', hx', hwx'⟩)
  · exact (hΩ _ _).2 (emb_mem_toTorus.2 (D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc x)))
  · exact hfar hx (emb_mem_toTorus.2 (Finset.mem_singleton_self x))
  · obtain ⟨y, hy, hzy⟩ := hz
    refine (Metric.infDist_le_dist_of_mem (emb_mem_toTorus.2 (Finset.mem_compl.2 hy))).trans ?_
    rw [dist_eq_norm, Scales.norm_emb_sub]
    gcongr

end DomainSeq

namespace MinimiserConstants

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}

/-- **`eq:join-plaquettes` from a lower bound of the distance** (Core, `lem:join-plaquettes`, "The
comparison").  Let `D` be a sequence with a block size `M ≥ M_c` and a separation `R ≥ 27` which
fits the numbers `K` (at an operation, the sequence `{Ω^𝖸_i}`), `W` a support of it, and `U₁`,
`U₂` configurations on `W` critical in `𝔘_W(a^v_0)` for data `V₁`, `V₂`, with `V₁` regular with
the constant `ε_⋆`.  Let the data agree on the bonds of the layers in `W` off a set `𝒪` of bonds
(the set `S₂` of the Core), and let `‖V₁(b) V₂(b)⁻¹ - 1‖ ≤ C_s σ` on the bonds of `𝒪` in `W`
(`cor:axial-straight`),
with `σ ≤ 4 B₃ a_∘` (`eq:join-smallness`) and `8 C_s B₃ a_∘ ≤ r_G` (`eq:a-star`), so that
`C_s σ ≤ r_G` and `‖B‖ ≤ (π/2) C_s σ ≤ 2 C_s σ`.  If the weighted distance from the centres of the
blocks of the corners (`SmallFieldBlocks.bc`) of a plaquette `p` of `W` with corners in the layers
of indices at least `j` and `(a_j/a_0)² |U₁(∂p) - 1| ≤ c_p` to the ends of the bonds of `𝒪` in `W`
is at least `27 M_c m + D/2`, then

`(a_j/a_0)² |U₂(∂p) - 1| ≤ (a_j/a_0)² |U₁(∂p) - 1| + C₃₅ e^{-¼ δ₂ D} L^{-16 m} σ`,

`C₃₅ = 2 C_p C_c C_s = 20 C_c C_s`, if `32 log L ≤ 27 δ₂ M_c`
(`TwoMinimisersComparison.plaqDev_le_of_bondDeviation_le`).  In the Core,
`m = max {|i₀ - j| - 2, 0}`. -/
theorem TwoMinimisersComparison.joinPlaquettes_of_le_siteDist
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hδ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc) {S : Scales} (hSL : S.L = L) {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (hD : K.Fits D) (heMc : eMc ≤ e) (hR : 27 ≤ R)
    {V₁ V₂ : Data G S} {U₁ U₂ : SupportField G W.sites}
    (hU₁ : IsCritical hr D W.sites hG K.a₀v V₁ U₁) (hU₂ : IsCritical hr D W.sites hG K.a₀v V₂ U₂)
    (hV₁ : IsRegularData hr D W.sites V₁ (K.εStar Kd eMc))
    (O : (i : ℕ) → Set (Fin 4 × Site (S.cellNum i)))
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        V₂ i b.1 b.2 = V₁ i b.1 b.2)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        bondDeviation (V₁ i) (V₂ i) b ≤ ENNReal.ofReal (Q.Cs * σ))
    (hQr : 8 * Q.Cs * K.B₃ * Q.aCirc ≤ r) (hsmall : σ ≤ 4 * K.B₃ * Q.aCirc) {j : ℕ}
    {x : Site S.size} {μ ν : Fin 4} (hW : plaqCorners x μ ν ⊆ W.sites)
    (hj : ∀ z ∈ plaqCorners x μ ν, j ≤ D.toDomSeq.sc z)
    (hp : ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) ≤
      twoMinimisersThreshold N) {m : ℕ} {Dc : ℝ}
    (hd : ∀ z ∈ plaqCorners x μ ν, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        ∀ y ∈ bondEnds b, 27 * (S.L : ℝ) ^ eMc * m + Dc / 2 ≤
          D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y)) :
    ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₂.extend V₂.background) (x, μ, ν) ≤
      ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) +
        20 * Q.Cc * Q.Cs * Real.exp (-(Q.δ₂ / 4 * Dc)) * ((S.L : ℝ) ^ (16 * m))⁻¹ * σ := by
  have hCs := Q.Cs_pos
  have hCc := Q.Cc_nonneg
  have hsm : 2 * (Q.Cs * σ) ≤ 8 * Q.Cs * K.B₃ * Q.aCirc := by nlinarith
  have h₂ := h.plaqDev_le_of_bondDeviation_le W hD heMc hR hU₁ hU₂ hV₁ O hV
    (mul_nonneg hCs.le hσ) hdev (by linarith [hr.pos]) hsm hW hj hp hd
  have hexp := S.exp_neg_half_mul_le_inv_pow (R := 27) le_rfl le_rfl Q.δ₂_pos (hSL ▸ hδ) m
  push_cast at hexp
  have hsplit : Real.exp (-(Q.δ₂ / 2 * (27 * (S.L : ℝ) ^ eMc * m + Dc / 2))) =
      Real.exp (-(Q.δ₂ / 2 * (27 * (S.L : ℝ) ^ eMc * m))) * Real.exp (-(Q.δ₂ / 4 * Dc)) := by
    rw [← Real.exp_add]
    ring_nf
  have hE := Real.exp_pos (-(Q.δ₂ / 4 * Dc))
  calc _ ≤ _ := h₂
    _ = ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) +
        20 * Q.Cc * Q.Cs * Real.exp (-(Q.δ₂ / 4 * Dc)) *
          Real.exp (-(Q.δ₂ / 2 * (27 * (S.L : ℝ) ^ eMc * m))) * σ := by
      rw [hsplit]
      ring
    _ ≤ _ := by
      gcongr

end MinimiserConstants

end WilsonLoop

end CoreLean
