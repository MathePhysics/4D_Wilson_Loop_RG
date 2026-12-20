import CoreLean.GridDG2

/-! # `lem:derived-grid-maps`, DG3: `τ(Ω_l(Z)) = Ω_l(τ(Z))`

The cubes of `Ω_1(Z)` and of `Ω_{l+1}(Z)` are the cubes of the grid whose fine balls of the radii `h + M₁` and
`h + 27M_cL^l + 1` about the centre lie in `Z`, respectively in `Ω_l(Z)` (`minimalFirst_eq`, `minimalNext_eq`, with
`ballCubes`). The grid map carries these unions (`WGrid.ballCubes_map`), and so the domains of the minimal sequences
(`WGrid.minimalDomain_map`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField

section Gen

variable (S : SeqDom)

/-- The cubes of the grid of the side `L^{a+b}a₀` whose fine ball of the radius `R` about the centre lies in `A`. -/
def ballCubes (a b R : ℕ) (A : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  cubesOf S (piSide (S := S) a b)
    {c | c ∈ Lat (ellT S.L S.mT) (piSide (S := S) a b) ∧ ∀ y, Blocks.dinf y (crd S 0 c) ≤ R → S.ef y ∈ A}

lemma piSide_odd (a b : ℕ) :
    piSide (S := S) a b = ((2 * (S.L ^ (a + b) / 2) + 1 : ℕ) : ℝ) * SequenceAverages.a0 S := by
  rw [WalkFamilies.piSide_eq, Nat.two_mul_div_two_add_one_of_odd (S.L_odd.pow)]

lemma dinf_self_le {N0 : ℕ} [NeZero N0] (x : Site N0) (R : ℕ) : Blocks.dinf x x ≤ R := by
  have : Blocks.dinf x x = 0 := Nat.le_zero.1 (Finset.sup_le fun ν _ => by rw [sub_self, Blocks.cd_zero])
  omega

lemma gridSide_eq_piSide (mc j : ℕ) : gridSide S (S.L ^ mc) j = piSide (S := S) mc j := by
  rw [WalkFamilies.piSide_eq]
  unfold gridSide sp
  push_cast
  ring

/-- **The cubes of `Ω_1(Z)`** as the cubes of `π^{M_c}_1` whose fine ball of the radius `h₁ + M₁` lies in `Z`. -/
theorem minimalFirst_eq (m₁ mc : ℕ) {hZ : ℕ} {C : Set (Tor (ellT S.L S.mT))}
    (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) :
    minimalFirst S m₁ mc (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) =
      ballCubes S mc 1 (S.L ^ (mc + 1) / 2 + S.L ^ m₁)
        (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) := by
  unfold minimalFirst ballCubes
  rw [gridSide_eq_piSide]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hc => ?_
  rw [piSide_odd] at hc ⊢
  have h := cond_le_iff hC hc (D := S.L ^ m₁) (Nat.one_le_pow _ _ S.Lpos)
  push_cast at h ⊢
  exact h

/-- **The cubes of `Ω_{l+1}`** from `Ω = Ω_l`, as the cubes of `π^{M_c}_{l+1}` whose fine ball of the radius
`h + 27M_cL^l + 1` lies in `Ω`. -/
theorem minimalNext_eq (mc l : ℕ) {hZ : ℕ} {C : Set (Tor (ellT S.L S.mT))}
    (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) :
    minimalNext S mc l (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) =
      ballCubes S mc (l + 1) (S.L ^ (mc + (l + 1)) / 2 + (27 * S.L ^ (mc + l) + 1))
        (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) := by
  unfold minimalNext ballCubes
  rw [gridSide_eq_piSide, gridSide_eq_piSide]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hc => ?_
  have e : 27 * piSide (S := S) mc l = ((27 * S.L ^ (mc + l) : ℕ) : ℝ) * SequenceAverages.a0 S := by
    rw [WalkFamilies.piSide_eq]; push_cast; ring
  rw [e]
  rw [piSide_odd] at hc ⊢
  exact cond_lt_iff hC hc _

end Gen

namespace WGrid

variable (G : WGrid)

/-- A site of `X` whose image is a cell centre is a cell centre. -/
lemma lat_of_map {a b : ℕ} (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T')
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X)
    (h : G.T'.ef (G.τ.map x₀) ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b)) :
    G.T.ef x₀ ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b) := by
  have hin := inLat_of_mem_lat G.T' h
  refine mem_lat_of_inLat G.T fun μ => ?_
  have hmod := G.τ.val_modEq' hv hdN hdN' hx₀ μ
  have hl := hin μ
  rw [show G.T'.L = G.S.L from G.hL] at hl
  have h0 : ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ ((G.τ.map x₀ μ).val : ℤ) :=
    Int.natCast_dvd_natCast.2 (dvd_val_of_isMul hdN' hl)
  exact isMul_of_dvd_val ((Int.ModEq.dvd_iff hmod).1 h0)

/-- **The grid map carries the unions `ballCubes`.** -/
theorem ballCubes_map {a b R : ℕ} (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T')
    (hRh : G.S.L ^ (a + b) / 2 ≤ R) (hR : 2 * R < SequenceAverages.N0 G.T) (hR' : 2 * R < SequenceAverages.N0 G.T')
    {A : Set (Tor (ellT G.T.L G.T.mT))} {A' : Set (Tor (ellT G.T'.L G.T'.mT))} (hAX : G.T.ef ⁻¹' A ⊆ G.X)
    (hAA : G.T'.ef ⁻¹' A' = G.τ.map '' (G.T.ef ⁻¹' A)) :
    G.T'.ef ⁻¹' ballCubes G.T' a b R A' = G.τ.map '' (G.T.ef ⁻¹' ballCubes G.T a b R A) := by
  -- the fine sites of a cell are within `L^{a+b}/2` of its centre
  have hcellT : ∀ {c : Tor (ellT G.T.L G.T.mT)}, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b) →
      ∀ x, G.T.ef x ∈ cell (piSide (S := G.T) a b) c → Blocks.dinf x (crd G.T 0 c) ≤ R := by
    intro c hc x hx
    rw [piSide_odd] at hc hx
    have h1 := mem_cell.1 hx
    rw [norm_ef_sub_lat hc] at h1
    have ha := a0_pos' G.T
    have h2 : (Blocks.dinf x (crd G.T 0 c) : ℝ) < (G.T.L ^ (a + b) / 2 : ℕ) + 1 := by
      have : (Blocks.dinf x (crd G.T 0 c) : ℝ) * SequenceAverages.a0 G.T <
          (((G.T.L ^ (a + b) / 2 : ℕ) : ℝ) + 1) * SequenceAverages.a0 G.T := by push_cast at h1 ⊢; nlinarith
      exact lt_of_mul_lt_mul_right this ha.le
    have h3 : Blocks.dinf x (crd G.T 0 c) < G.T.L ^ (a + b) / 2 + 1 := by exact_mod_cast h2
    have : G.T.L ^ (a + b) / 2 ≤ R := hRh
    omega
  have hcellT' : ∀ {c : Tor (ellT G.T'.L G.T'.mT)}, c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b) →
      ∀ x, G.T'.ef x ∈ cell (piSide (S := G.T') a b) c → Blocks.dinf x (crd G.T' 0 c) ≤ R := by
    intro c hc x hx
    rw [piSide_odd] at hc hx
    have h1 := mem_cell.1 hx
    rw [norm_ef_sub_lat hc] at h1
    have ha := a0_pos' G.T'
    have h2 : (Blocks.dinf x (crd G.T' 0 c) : ℝ) < (G.T'.L ^ (a + b) / 2 : ℕ) + 1 := by
      have : (Blocks.dinf x (crd G.T' 0 c) : ℝ) * SequenceAverages.a0 G.T' <
          (((G.T'.L ^ (a + b) / 2 : ℕ) : ℝ) + 1) * SequenceAverages.a0 G.T' := by push_cast at h1 ⊢; nlinarith
      exact lt_of_mul_lt_mul_right this ha.le
    have h3 : Blocks.dinf x (crd G.T' 0 c) < G.T'.L ^ (a + b) / 2 + 1 := by exact_mod_cast h2
    have : G.T'.L ^ (a + b) / 2 ≤ R := by rw [show G.T'.L = G.S.L from G.hL]; exact hRh
    omega
  have hps : piSide (S := G.T') a b = piSide (S := G.T) a b := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    show ((G.S'.L ^ (a + b) : ℕ) : ℝ) * eta G.S'.L G.S'.k = ((G.S.L ^ (a + b) : ℕ) : ℝ) * eta G.S.L G.S.k
    rw [G.hL, G.hk]
  -- the ball condition at a centre in `X` and at its image
  have hball : ∀ {c : Tor (ellT G.T.L G.T.mT)}, crd G.T 0 c ∈ G.X →
      ((∀ y, Blocks.dinf y (crd G.T 0 c) ≤ R → G.T.ef y ∈ A) ↔
        (∀ y', Blocks.dinf y' (crd G.T' 0 (G.cellMap c)) ≤ R → G.T'.ef y' ∈ A')) := by
    intro c hcX
    have e : crd G.T' 0 (G.cellMap c) = G.τ.map (crd G.T 0 c) := crd_ef0 _
    rw [e]
    have := G.τ.ball_iff hAX hcX hR hR'
    rw [← hAA] at this
    exact this
  ext y'
  constructor
  · rintro hy'
    obtain ⟨c', ⟨hc'L, hc'b⟩, hyc'⟩ := Set.mem_iUnion₂.1 hy'
    obtain ⟨x₀, hx₀A, hx₀e⟩ : crd G.T' 0 c' ∈ G.τ.map '' (G.T.ef ⁻¹' A) := by
      rw [← hAA]; exact hc'b _ (dinf_self_le _ _)
    have hx₀ := hAX hx₀A
    have hc'L1 := hc'L
    rw [piSide_odd] at hc'L1
    have hc'e := ef_crd_of_lat G.T' hc'L1
    have hcL := G.lat_of_map hv hdN hdN' hx₀ (by rw [hx₀e, hc'e]; exact hc'L)
    have hcrd : crd G.T 0 (G.T.ef x₀) = x₀ := crd_ef0 x₀
    have hcm : G.cellMap (G.T.ef x₀) = c' := by
      unfold cellMap
      rw [hcrd, hx₀e]
      exact hc'e
    have hb : ∀ y, Blocks.dinf y (crd G.T 0 (G.T.ef x₀)) ≤ R → G.T.ef y ∈ A :=
      (hball (by rw [hcrd]; exact hx₀)).2 (by rw [hcm]; exact hc'b)
    -- `y'` is the image of a site of the cell of `ef x₀`
    have hy'A : G.T'.ef y' ∈ A' := hc'b _ (hcellT' hc'L y' hyc')
    obtain ⟨x, hxA, rfl⟩ : y' ∈ G.τ.map '' (G.T.ef ⁻¹' A) := by rw [← hAA]; exact hy'A
    have hxc : G.T.ef x ∈ cell (piSide (S := G.T) a b) (G.T.ef x₀) := by
      have h1 := (G.mem_cell_map hcL (by rw [hcrd]; exact hx₀) (hAX hxA) (piSide (S := G.T') a b)).1
      rw [hcm] at h1
      have h2 := h1 hyc'
      rwa [hps] at h2
    exact ⟨x, Set.mem_iUnion₂.2 ⟨_, ⟨hcL, hb⟩, hxc⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, ⟨hcL, hcb⟩, hxc⟩ := Set.mem_iUnion₂.1 hx
    have hcX : crd G.T 0 c ∈ G.X := hAX (hcb _ (dinf_self_le _ _))
    have hxX : x ∈ G.X := hAX (hcb _ (hcellT hcL x hxc))
    have hc'L : G.cellMap c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b) := G.cellMap_lat hv hdN hdN' hcL hcX
    refine Set.mem_iUnion₂.2 ⟨G.cellMap c, ⟨hc'L, (hball hcX).1 hcb⟩, ?_⟩
    rw [hps]
    exact (G.mem_cell_map hcL hcX hxX _).2 hxc

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`τ(Ω_l(Z)) = Ω_l(τ(Z))`**: for a union `Z` of cubes of an odd grid whose fine sites lie in `X`, and a union `Z'`
of cubes of an odd grid of the second setting whose fine sites are the images, the fine sites of the domains of the
minimal sequences of `Z'` are the images of those of `Z`, for `1 ≤ l ≤ l₀`, given `M_cL^{l₀} ∣ v`. -/
theorem minimalDomain_map {m₁ mc m₀ : ℕ}
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (mc + m₀) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hm0 : mc + m₀ ≤ G.T.mT + G.T.k) (hm0' : mc + m₀ ≤ G.T'.mT + G.T'.k)
    (hsz : 2 * (G.S.L ^ (mc + m₀) + 27 * G.S.L ^ (mc + m₀) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.T)
    (hsz' : 2 * (G.S.L ^ (mc + m₀) + 27 * G.S.L ^ (mc + m₀) + G.S.L ^ m₁ + 1) < SequenceAverages.N0 G.T')
    {hZ hZ' : ℕ} {C : Set (Tor (ellT G.T.L G.T.mT))} {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * hZ' + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    (hZX : G.T.ef ⁻¹' cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C ⊆ G.X)
    (hZZ : G.T'.ef ⁻¹' cubesOf G.T' (((2 * hZ' + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C)) :
    ∀ l, 1 ≤ l → l ≤ m₀ →
      G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc (cubesOf G.T' (((2 * hZ' + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C') l =
        G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc
          (cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) l) ∧
      G.T.ef ⁻¹' minimalDomain G.T m₁ mc (cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) l ⊆
        G.X := by
  have eL : G.T'.L = G.S.L := G.hL
  have hLpos := G.S.Lpos
  -- the divisibilities and sizes at a level `l ≤ m₀`
  have hvl : ∀ l, l ≤ m₀ → G.τ.isId = false → ∀ μ, ((G.S.L ^ (mc + l) : ℕ) : ℤ) ∣ G.τ.v μ := fun l hl hi μ =>
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (by omega))).trans (hv hi μ)
  have hdNl : ∀ l, l ≤ m₀ → G.S.L ^ (mc + l) ∣ SequenceAverages.N0 G.T := fun l hl => by
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := hm0; omega)) _
  have hdNl' : ∀ l, l ≤ m₀ → G.S.L ^ (mc + l) ∣ SequenceAverages.N0 G.T' := fun l hl => by
    rw [SequenceAverages.N0_eq, eL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := hm0'; omega)) _
  have hpow : ∀ l, l ≤ m₀ → G.S.L ^ (mc + l) ≤ G.S.L ^ (mc + m₀) := fun l hl =>
    Nat.pow_le_pow_right hLpos (by omega)
  intro l hl1 hlm
  induction l, hl1 using Nat.le_induction with
  | base =>
    have hR : G.S.L ^ (mc + 1) / 2 + G.S.L ^ m₁ ≤
        G.S.L ^ (mc + m₀) + 27 * G.S.L ^ (mc + m₀) + G.S.L ^ m₁ + 1 := by
      have := Nat.div_le_self (G.S.L ^ (mc + 1)) 2
      have := hpow 1 hlm
      omega
    show G.T'.ef ⁻¹' minimalFirst G.T' m₁ mc _ = G.τ.map '' (G.T.ef ⁻¹' minimalFirst G.T m₁ mc _) ∧
      G.T.ef ⁻¹' minimalFirst G.T m₁ mc _ ⊆ G.X
    rw [minimalFirst_eq G.T' m₁ mc hC', minimalFirst_eq G.T m₁ mc hC]
    have eR : G.T'.L ^ (mc + 1) / 2 + G.T'.L ^ m₁ = G.S.L ^ (mc + 1) / 2 + G.S.L ^ m₁ := by rw [eL]
    rw [eR]
    refine ⟨G.ballCubes_map (hvl 1 hlm) (hdNl 1 hlm) (hdNl' 1 hlm) (Nat.le_add_right _ _)
      (lt_of_le_of_lt (by omega) hsz) (lt_of_le_of_lt (by omega) hsz') hZX hZZ, ?_⟩
    rw [← minimalFirst_eq G.T m₁ mc hC]
    exact (Set.preimage_mono (minimalDomain_one_subset G.T m₁ mc _)).trans hZX
  | succ l hl ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    obtain ⟨C₁, hC₁, e₁⟩ := minimalDomain_cubes G.T m₁ mc
      (cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) (n := n + 1) (by omega)
    obtain ⟨C₁', hC₁', e₁'⟩ := minimalDomain_cubes G.T' m₁ mc
      (cubesOf G.T' (((2 * hZ' + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C') (n := n + 1) (by omega)
    rw [gridSide_eq_piSide, piSide_odd] at e₁ hC₁ e₁' hC₁'
    have hR : G.S.L ^ (mc + (n + 1 + 1)) / 2 + (27 * G.S.L ^ (mc + (n + 1)) + 1) ≤
        G.S.L ^ (mc + m₀) + 27 * G.S.L ^ (mc + m₀) + G.S.L ^ m₁ + 1 := by
      have := Nat.div_le_self (G.S.L ^ (mc + (n + 1 + 1))) 2
      have := hpow (n + 1 + 1) hlm
      have := hpow (n + 1) (by omega)
      omega
    show G.T'.ef ⁻¹' minimalNext G.T' mc (n + 1) (minimalDomain G.T' m₁ mc _ (n + 1)) =
        G.τ.map '' (G.T.ef ⁻¹' minimalNext G.T mc (n + 1) (minimalDomain G.T m₁ mc _ (n + 1))) ∧
      G.T.ef ⁻¹' minimalNext G.T mc (n + 1) (minimalDomain G.T m₁ mc _ (n + 1)) ⊆ G.X
    have hsub : minimalNext G.T mc (n + 1) (minimalDomain G.T m₁ mc
        (cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) (n + 1)) ⊆
        minimalDomain G.T m₁ mc (cubesOf G.T (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) (n + 1) :=
      minimalDomain_succ_subset G.T m₁ mc _ (n + 1)
    rw [e₁] at ih1 ih2 hsub ⊢
    rw [e₁'] at ih1 ⊢
    rw [minimalNext_eq G.T' mc (n + 1) hC₁', minimalNext_eq G.T mc (n + 1) hC₁]
    have eR : G.T'.L ^ (mc + (n + 1 + 1)) / 2 + (27 * G.T'.L ^ (mc + (n + 1)) + 1) =
        G.S.L ^ (mc + (n + 1 + 1)) / 2 + (27 * G.S.L ^ (mc + (n + 1)) + 1) := by rw [eL]
    rw [eR]
    refine ⟨G.ballCubes_map (hvl _ hlm) (hdNl _ hlm) (hdNl' _ hlm) (Nat.le_add_right _ _)
      (lt_of_le_of_lt (by omega) hsz) (lt_of_le_of_lt (by omega) hsz') ih2 ih1, ?_⟩
    rw [← minimalNext_eq G.T mc (n + 1) hC₁]
    exact (Set.preimage_mono hsub).trans ih2

end WGrid

end GridMaps
end CoreLean
