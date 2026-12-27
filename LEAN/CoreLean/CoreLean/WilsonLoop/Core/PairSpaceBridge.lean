module

public import CoreLean.WideClassCover
public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.SequenceNorms

/-!
# The spaces of pairs and upstream's cubes of the classes — bridges

The spaces of pairs of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:pair-space`,
`def:pair-space-layers`; `Core/PairSpace.lean`, `Core/LayerPairSpace.lean`) ask for gauges on cubes
of the covering space `ℤ⁴` of the torus.  Upstream's `CoreLean/WideClassCover.lean` formalises the
same cubes (`Blocks.Box`, `Blocks.DomSeq.LiftCube`) and the regularity on the wide class
(`Blocks.DomSeq.RegWide`, Core `def:regular-pairs`(ii)) in the units `a₀ = 1`.  This file
identifies the two encodings.  Upstream's transports (`Transports.transports`, `lem:transports`)
apply to our pairs directly, through `IsLayerPairRep.regA` and `PairOn.toConfig_eq_expMul`; its
results on the wide class (`Blocks.DomSeq.wide_cube`, `wide_class_lift`) apply to the pairs whose
real part is given `RegWide`, which `regWide_iff_hasGaugeOn` states in our terms.

## Main statements

* `CoreLean.WilsonLoop.CoverBox.sites_cube`, `CoreLean.LatticePaths.ofs_zero_eq_proj`: the cube
  `CoverBox.cube c s` of the covering space is upstream's `Blocks.Box c s`, and its projection
  `ofs 0` to the torus is upstream's `Blocks.proj`.
* `CoreLean.WilsonLoop.CoverBox.isUnionOfCubes_pow_iff`: our congruence of the corners of a union of
  cubes of a grid of side `L^e` is upstream's, `c_ν + h_e ≡ 0 (mod L^e)` with `h_e = (L^e - 1)/2`.
* `CoreLean.WilsonLoop.CoverBox.isClassCube_cube_iff_liftCube`,
  `CoreLean.WilsonLoop.DomainSeq.isClassCube_cube_iff_liftCube`: a cube of the class of the index
  `j` (Core, `def:regular-pairs`(i)) is upstream's `LiftCube m j (20 M a_j)` of the class.
* `CoreLean.WilsonLoop.regWide_iff_hasGaugeOn`: upstream's regularity on the wide class (to the
  first order) is `HasGaugeOn` on every cube of the wide class, with the rescaling `A ↦ η A` of the
  gauge to the units `a₀ = η`.
* `CoreLean.WilsonLoop.PairOn.eqOnBondsIn_toConfig_expMul`, `PairOn.toConfig_eq_expMul`: the
  configuration `𝐔 = e^{i a₀ A'} U` of a pair is upstream's `expMul 1 (a₀ A') U`.
* `CoreLean.WilsonLoop.IsLayerPairRep.regA`: a pair of several scales on the whole torus satisfies
  upstream's `Transports.RegA` (the first bound of `eq:regular-complex`), for `Ω_{j+1} = ∅`.
* `CoreLean.WilsonLoop.IsLayerPairRep.hasGaugeOn_of_liftCube`: it has the gauges on upstream's
  lifted cubes of the class of every index `i ≤ j`, and of every index for `Ω_{j+1} = ∅`
  (`IsLayerPairRep.hasGaugeOn_of_liftCube_of_empty`).
* `CoreLean.WilsonLoop.IsLayerPairRep.isOfSizeOn_Ω`: its second entry is of the size
  `max_n α_{0,n}` in divergence form on every domain `Ω_i` (`def:regular-pairs`(v)), for
  `Ω_{j+1} = ∅`.

## What does not bridge

* **The wide class.**  `def:pair-space-layers`(ii) asks for gauges on the cubes of the class (sides
  at most `20 M a_n`), upstream's `RegWide` on those of the wide class (sides at most `20 L M a_n`).
  A pair of several scales is regular on the class (`IsLayerPairRep.hasGaugeOn_of_liftCube`).  This
  is not a gap of the Core: the regularity on the wide class which the operators need is taken at
  the block size `M₁`, from the plaquettes and the current of the base (`lem:base-setting`,
  `lem:plaquette-fields`, `lem:reference-setting`), not from the gauges of (ii).  A bridge from the
  spaces of several scales to the operators goes through the base and those lemmas;
  `regWide_iff_hasGaugeOn` is its last step.
* **The divergence form.**  Upstream's `Transports.DivSize` asks more than `def:regular-pairs`(v):
  its Hölder bounds of `K`, `ψ` at the scale `j` are taken over all the pairs of sites of the torus,
  for every `j ≤ k` (`Transports.HolderAt`), those of (v) over the pairs of sites of `Ω_j` only (an
  upstream deviation).  So a pair of several scales does not give `DivSize`; what it gives is the
  form (v) of the Core (`IsLayerPairRep.isOfSizeOn_Ω`), the pairs of a layer being counted by their
  first site (`def:evaluation-pairs`(E4)).

## Implementation notes

* Upstream works in the units `a₀ = 1`: a gauge `U^u = e^{iA}` of upstream is a gauge
  `U^u = e^{i η A/η}` of ours, at the fine spacing `η`, and the bounds `‖A‖ ≤ (s/a_j) α a_j^{-1}`,
  `‖∂A‖ ≤ (s/a_j) α a_j^{-2}` in the units `a₀ = 1` are our
  `a_j ‖A‖_∞, a_j² ‖∇_{id} A‖_∞ ≤ (s_□/a_j) α` with `a_j = L^j η` (`Blocks.DomSeq.spacing`).  For
  our scales `η = a₀ = L^{-k}` and `a_j = L^{j-k}` (`DomainSeq.toDomSeq_spacing`).
* Upstream's gauge transformation is a map to `GL_N` with values in `G` on the cube; ours takes its
  values in `G` everywhere.  They are related by continuing upstream's by `1` off the cube.
-/

@[expose] public section

open Finset Matrix Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The projection of the covering space** `ℤ⁴ → (ℤ/n)⁴` of `LatticePaths.ofs` from the origin is
upstream's `Blocks.proj`. -/
theorem LatticePaths.ofs_zero_eq_proj [NeZero n] (z : Fin 4 → ℤ) :
    LatticePaths.ofs (0 : Site n) z = Blocks.proj z :=
  zero_add _

namespace WilsonLoop

open LatticePaths

/-! ### Cubes of the covering space -/

namespace CoverBox

/-- The cube of the covering space with the corner `c` and the side `s`: the sites `z` with
`c ν ≤ z ν < c ν + s` (upstream's `Blocks.Box c s`, `CoverBox.sites_cube`). -/
def cube (c : Fin 4 → ℤ) (s : ℕ) : CoverBox := ⟨c, fun _ ↦ s⟩

variable {B : CoverBox} {c : Fin 4 → ℤ} {s : ℕ}

@[simp]
theorem cube_corner : (cube c s).corner = c := rfl

@[simp]
theorem cube_len (ν : Fin 4) : (cube c s).len ν = s := rfl

/-- **The cube with the corner `c` and the side `s` is upstream's `Blocks.Box c s`.** -/
theorem sites_cube : (cube c s).sites = Blocks.Box c s := rfl

@[simp]
theorem side_cube : (cube c s).side = s :=
  sup_const univ_nonempty s

theorem isCube_cube : (cube c s).IsCube := fun _ _ ↦ rfl

/-- The sides of a cube are its longest side. -/
theorem IsCube.len_eq_side (h : B.IsCube) (ν : Fin 4) : B.len ν = B.side :=
  le_antisymm (B.len_le_side ν) (Finset.sup_le fun μ _ ↦ (h μ ν).le)

/-- A cube is the cube with its corner and its side. -/
theorem IsCube.eq_cube (h : B.IsCube) : B = cube B.corner B.side :=
  CoverBox.ext rfl (funext h.len_eq_side)

theorem isCube_iff_eq_cube : B.IsCube ↔ B = cube B.corner B.side :=
  ⟨IsCube.eq_cube, fun h ↦ h ▸ isCube_cube⟩

/-- **The congruence of the corners of a union of cubes is upstream's**: for a grid of side `L^e`,
`L ≥ 1`, the condition `L^e ∣ c_ν + (L^e - 1)/2` of `IsUnionOfCubes` is upstream's
`(c_ν + h_e) % L^e = 0` with `h_e = Blocks.half L e` (`WideClassCover.lean`, `LiftCube`). -/
theorem isUnionOfCubes_pow_iff {L : ℕ} (hL : 0 < L) (e : ℕ) :
    B.IsUnionOfCubes (L ^ e) ↔
      ∀ ν, (B.corner ν + Blocks.half L e) % (L ^ e : ℤ) = 0 ∧ L ^ e ∣ B.len ν := by
  have hpos : 0 < L ^ e := pow_pos hL e
  have hh : (((L ^ e : ℕ) : ℤ) - 1) / 2 = (Blocks.half L e : ℤ) := by
    unfold Blocks.half; omega
  refine forall_congr' fun ν ↦ and_congr_left' ?_
  rw [hh, Int.dvd_iff_emod_eq_zero, Nat.cast_pow]

/-! ### The cubes of the classes -/

variable [NeZero n]

/-- **A cube of the class of the index `j` is upstream's lifted cube of the class** (Core,
`def:regular-pairs`(i)): for a sequence of domains `Ω` whose sets are those of upstream's
sequence `S`, the cube with the corner `c` and the side `s` is a cube of the class of the index
`j` for the block size `M = L^m` (`IsClassCube` with the side `M a_j = L^{m+j}` of the grid) iff it
is `S.LiftCube m j (20 M a_j) c s`. -/
theorem isClassCube_cube_iff_liftCube (S : Blocks.DomSeq n) {Ω : ℕ → Finset (Site n)}
    (hΩ : ∀ i, (Ω i : Set (Site n)) = S.Ω i) (m j : ℕ) (c : Fin 4 → ℤ) (s : ℕ) :
    (cube c s).IsClassCube (S.L ^ (m + j)) Ω j ↔
      S.LiftCube m j (20 * S.L ^ m * S.L ^ j) c s := by
  have hmem : ∀ i (x : Site n), x ∈ Ω i ↔ x ∈ S.Ω i := fun i x ↦ by
    rw [← hΩ i, mem_coe]
  have h10 : 10 * S.L ^ (j + m) = 10 * S.L ^ m * S.L ^ j := by ring
  have h20 : 20 * S.L ^ (j + m) = 20 * S.L ^ m * S.L ^ j := by ring
  rw [add_comm m j]
  simp only [IsClassCube, IsSizedCube, isUnionOfCubes_pow_iff S.L_odd.pos, side_cube, cube_corner,
    cube_len, sites_cube, ofs_zero_eq_proj, mem_sdiff, hmem, Blocks.DomSeq.LiftCube, h10, h20]
  constructor
  · rintro ⟨⟨-, hu, h₁, h₂⟩, hsub, hz⟩
    exact ⟨fun ν ↦ (hu ν).1, (hu 0).2, h₁, h₂, hsub, hz⟩
  · rintro ⟨hc, hd, h₁, h₂, hsub, hz⟩
    exact ⟨⟨isCube_cube, fun ν ↦ ⟨hc ν, hd⟩, h₁, h₂⟩, hsub, hz⟩

/-- A box of the covering space is a cube of the class of the index `j` iff it is a cube and
upstream's lifted cube of the class with its corner and its side (Core, `def:regular-pairs`(i);
`isClassCube_cube_iff_liftCube`). -/
theorem isClassCube_iff_liftCube (S : Blocks.DomSeq n) {Ω : ℕ → Finset (Site n)}
    (hΩ : ∀ i, (Ω i : Set (Site n)) = S.Ω i) (m j : ℕ) :
    B.IsClassCube (S.L ^ (m + j)) Ω j ↔
      B.IsCube ∧ S.LiftCube m j (20 * S.L ^ m * S.L ^ j) B.corner B.side := by
  constructor
  · intro h
    have hB : B.IsCube := h.1.1
    rw [hB.eq_cube, isClassCube_cube_iff_liftCube S hΩ] at h
    exact ⟨hB, h⟩
  · rintro ⟨hB, h⟩
    rw [hB.eq_cube, isClassCube_cube_iff_liftCube S hΩ]
    exact h

end CoverBox

/-- **The cubes of the classes of a sequence of domains are upstream's** (Core,
`def:regular-pairs`(i)): for the sequence `toDomSeq` of upstream, a cube of the class of the index
`j` for the block size `M = L^{e_M}` of a system of cubes is `LiftCube e_M j (20 M a_j)`. -/
theorem DomainSeq.isClassCube_cube_iff_liftCube {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT}
    {R : ℕ} (D : DomainSeq C.toScales e he R) (j : ℕ) (c : Fin 4 → ℤ) (s : ℕ) :
    (CoverBox.cube c s).IsClassCube (C.L ^ (C.eM + j)) D.Ω j ↔
      D.toDomSeq.LiftCube C.eM j (20 * C.L ^ C.eM * C.L ^ j) c s :=
  CoverBox.isClassCube_cube_iff_liftCube D.toDomSeq (fun _ ↦ rfl) C.eM j c s

/-! ### The regularity on the wide class -/

/-- `‖(r : ℂ) • X‖ = r ‖X‖` for `r ≥ 0`. -/
private theorem norm_ofReal_smul {r : ℝ} (hr : 0 ≤ r) (X : Mat) : ‖(r : ℂ) • X‖ = r * ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Upstream's regularity on the wide class is `HasGaugeOn` on the cubes of the wide class**
(Core, `def:regular-pairs`(ii), to the first order): `Blocks.DomSeq.RegWide G m U α R`, in the
units `a₀ = 1`, holds iff on every cube of the wide class of an index `j ≤ k` whose projection lies
in `R` there is a gauge `U^v = e^{i η A}` with `a_j ‖A‖_∞, a_j² ‖∇_{id} A‖_∞ ≤ (s_□/a_j) α`, at
the fine spacing `η > 0` and with `a_j = L^j η` (`HasGaugeOn`).  The two gauges differ by the
factor `η`: upstream's `A` is `η` times ours. -/
theorem regWide_iff_hasGaugeOn [NeZero n] (S : Blocks.DomSeq n) (G : GaugeGroup N) (m : ℕ)
    (U : Config N n) (α : ℝ) (R : Set (Site n)) {η : ℝ} (hη : 0 < η) :
    S.RegWide G m U α R ↔
      ∀ j ≤ S.k, ∀ (c : Fin 4 → ℤ) (s : ℕ),
        S.LiftCube m j (20 * S.L * S.L ^ m * S.L ^ j) c s →
        (∀ z ∈ Blocks.Box c s, Blocks.proj z ∈ R) →
        HasGaugeOn G η U (Blocks.Box c s) (S.spacing η j) (s * η / S.spacing η j * α) := by
  refine forall₂_congr fun j _ ↦ forall₂_congr fun c s ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos S.L_pos j
  have hr : (s : ℝ) * η / S.spacing η j * α = s / (S.L : ℝ) ^ j * α := by
    rw [Blocks.DomSeq.spacing]
    field_simp
  -- the bounds of the two gauges, `A` being ours and `η A` upstream's
  have h₁ : ∀ X : Mat, S.spacing η j * ‖X‖ ≤ s * η / S.spacing η j * α ↔
      ‖(η : ℂ) • X‖ ≤ s / (S.L : ℝ) ^ j * α / (S.L : ℝ) ^ j := fun X ↦ by
    rw [hr, norm_ofReal_smul hη.le, le_div_iff₀ hL, Blocks.DomSeq.spacing, mul_comm (η * _),
      mul_assoc]
  have h₂ : ∀ X Y : Mat, S.spacing η j ^ 2 * ‖(η : ℂ)⁻¹ • (X - Y)‖ ≤ s * η / S.spacing η j * α ↔
      ‖(η : ℂ) • X - (η : ℂ) • Y‖ ≤ s / (S.L : ℝ) ^ j * α / (S.L : ℝ) ^ (2 * j) := fun X Y ↦ by
    have e : S.spacing η j ^ 2 * ‖(η : ℂ)⁻¹ • (X - Y)‖ =
        (S.L : ℝ) ^ (2 * j) * ‖(η : ℂ) • X - (η : ℂ) • Y‖ := by
      rw [← smul_sub, ← Complex.ofReal_inv, norm_ofReal_smul (inv_nonneg.2 hη.le),
        norm_ofReal_smul hη.le, Blocks.DomSeq.spacing, pow_mul']
      field_simp
    rw [e, hr, le_div_iff₀ (pow_pos S.L_pos _), mul_comm]
  have hηI : ∀ X : Mat, (I * η) • X = I • ((η : ℂ) • X) := fun X ↦ smul_smul _ _ _ |>.symm
  constructor
  · rintro ⟨u, A, hu, hA, hdA, -⟩
    classical
    refine ⟨fun z ↦ if h : z ∈ Blocks.Box c s then ⟨u z, hu z h⟩ else 1,
      fun μ z ↦ ((η⁻¹ : ℝ) : ℂ) • A μ z, fun μ z hz hz' ↦ ?_, fun μ ν z h₀ h₁' h₂' h₃ ↦ ?_⟩
    · obtain ⟨hl, he, hb⟩ := hA μ z hz hz'
      have hηA : (η : ℂ) • ((η⁻¹ : ℝ) : ℂ) • A μ z = A μ z := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hη.ne', Complex.ofReal_one, one_smul]
      refine ⟨G.smul_mem_lie hl _, ?_, (h₁ _).2 (hηA ▸ hb)⟩
      simp only [hz, hz', ↓reduceDIte, hηI, hηA, ofs_zero_eq_proj]
      exact he
    · rw [h₂]
      simp only [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hη.ne', Complex.ofReal_one,
        one_smul]
      exact hdA μ ν z h₀ h₂' h₁' h₃
  · rintro ⟨v, A, hA, hdA⟩
    refine ⟨fun z ↦ (v z : GLN), fun μ z ↦ (η : ℂ) • A μ z, fun z _ ↦ (v z).2,
      fun μ z hz hz' ↦ ?_, fun μ ν z h₀ h₁' h₂' h₃ ↦ ?_, fun h ↦ absurd h Bool.false_ne_true⟩
    · obtain ⟨hl, he, hb⟩ := hA μ z hz hz'
      refine ⟨by simpa using G.smul_mem_lie hl η, ?_, (h₁ _).1 hb⟩
      rw [← hηI, ← ofs_zero_eq_proj]
      exact he
    · exact (h₂ _ _).1 (hdA μ ν z h₀ h₂' h₁' h₃)

/-! ### The configuration of a pair -/

/-- **The configuration of a pair is upstream's `expMul`** (Core, `def:pair-space`,
`def:pair-space-layers`: `𝐔 = e^{i a₀ A'} U`): if `𝐔 = e^{i a A'} U` on the bonds of `X`, then on
the bonds of `X` the configuration of the pair is `e^{i (a A')} U` of upstream's
`Differences.expMul` in the units `a₀ = 1`, with the real part continued by `1`. -/
theorem PairOn.eqOnBondsIn_toConfig_expMul [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}
    {q : PairOn N X} {U : SupportField G X} {a : ℝ} {A' : Form1 N n}
    (h : ∀ b, q.U b = expU ((I * a) • A' b.1.1 b.1.2) * (U b : GLN)) :
    EqOnBondsIn X q.toConfig (expMul 1 ((a : ℂ) • A') (U.extend 1).toConfig) := fun b hb ↦ by
  rw [PairOn.toConfig_of_mem _ hb, h, expMul, GField.toConfig, SupportField.extend_of_mem 1 U hb,
    Pi.smul_apply, Pi.smul_apply, smul_smul, mul_one]

/-- **On the whole torus the configuration of a pair is upstream's `expMul`**
(`PairOn.eqOnBondsIn_toConfig_expMul`), so that upstream's `Transports.transports`
(`lem:transports`) applies to it. -/
theorem PairOn.toConfig_eq_expMul [NeZero n] {G : GaugeGroup N}
    {q : PairOn N (univ : Finset (Site n))} {U : SupportField G univ} {a : ℝ} {A' : Form1 N n}
    (h : ∀ b, q.U b = expU ((I * a) • A' b.1.1 b.1.2) * (U b : GLN)) :
    q.toConfig = expMul 1 ((a : ℂ) • A') (U.extend 1).toConfig := by
  funext μ x
  exact PairOn.eqOnBondsIn_toConfig_expMul h (μ, x) (by simp)

/-! ### Pairs of several scales on the whole torus -/

section LayerPairs

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br β : ℝ} {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
  {D : DomainSeq C.toScales e he R} {j : ℕ} {α₀ α₁ : ℕ → ℝ} {bd : LayerBounds}
  {q : PairOn N (univ : Finset (Site C.size))} {U : SupportField G (univ : Finset (Site C.size))}
  {A' : Form1 N C.size} {F : SecondEntryForms N C.size}

/-- A site lies in the layer `X_m` of the whole torus of the index `m = min(j(x), j)`, `j(x)` its
scale (Core, `eq:layer-factor`, the remark after `def:sequence`). -/
theorem DomainSeq.mem_layerOf_univ_min_sc (D : DomainSeq C.toScales e he R) (j : ℕ)
    (x : Site C.size) : x ∈ layerOf D.Ω j univ (min (D.toDomSeq.sc x) j) := by
  rcases lt_or_ge (D.toDomSeq.sc x) j with hx | hx
  · rw [min_eq_left hx.le, layerOf_of_lt _ _ hx, univ_inter]
    exact D.mem_sdiff_sc x
  · rw [min_eq_right hx, layerOf_self, univ_inter, ← DomainSeq.mem_toDomSeq_Ω,
      D.toDomSeq.mem_iff]
    exact hx

/-- **A site of `Ω_i` in `X` lies in a layer `X_m` with `i ≤ m ≤ n`** (Core, `eq:layer-factor`). -/
theorem DomainSeq.exists_mem_layerOf (D : DomainSeq C.toScales e he R) {n i : ℕ} (hi : i ≤ n)
    {X : Finset (Site C.size)} {x : Site C.size} (hxX : x ∈ X) (hx : x ∈ D.Ω i) :
    ∃ m, i ≤ m ∧ m ≤ n ∧ x ∈ layerOf D.Ω n X m := by
  refine ⟨min (D.toDomSeq.sc x) n, le_min ((D.toDomSeq.mem_iff x i).1 (D.mem_toDomSeq_Ω.2 hx)) hi,
    min_le_right _ _, ?_⟩
  have h := D.mem_layerOf_univ_min_sc n x
  unfold layerOf at h ⊢
  split_ifs at h ⊢ <;> exact mem_inter.2 ⟨hxX, (mem_inter.1 h).2⟩

/-- For a sequence of domains with `Ω_{j+1} = ∅`, the domains `Ω_i` which contain a site have
`i ≤ j`. -/
theorem DomainSeq.le_of_mem_of_eq_empty (D : DomainSeq C.toScales e he R) {i : ℕ}
    {x : Site C.size} (hx : x ∈ D.Ω i) (hj : D.Ω (j + 1) = ∅) : i ≤ j := by
  by_contra hij
  have := D.Ω_anti (show j + 1 ≤ i by omega) hx
  rw [hj] at this
  exact Finset.notMem_empty x this

/-- **A pair of several scales on the whole torus satisfies upstream's `Transports.RegA`** (Core,
`def:pair-space-layers`(iii) against the first bound of `eq:regular-complex`, as used by
`lem:transports`): for a sequence of domains `D` with `Ω_{j+1} = ∅`, `β ≥ 0` (so that
`c_{j,n} ≤ 1`) and radii `0 ≤ α_{1,n} ≤ α₁'`, the form `a₀ A'` of upstream's units satisfies
`‖a₀ A'(b)‖ ≤ α₁' L^{-i}` on the bonds `b` of `Ω_i`, `i ≤ k`.  The bound on a bond of `Ω_i` comes
from the layer `n = min(j(x), j) ≥ i` of its base site `x`; `Ω_{j+1} = ∅` excludes the indices
`i > j`, which the conditions of the scale `j` do not control. -/
theorem IsLayerPairRep.regA
    (h : IsLayerPairRep C G βd Br D.Ω j (LayerBounds.ofRadii β j α₀ α₁) q U A' F) (hβ : 0 ≤ β)
    (hj : D.Ω (j + 1) = ∅) {α₁' : ℝ} (h₀ : ∀ m ≤ j, 0 ≤ α₁ m) (h₁ : ∀ m ≤ j, α₁ m ≤ α₁') :
    Transports.RegA D.toDomSeq ((C.spacing 0 : ℂ) • A') α₁' := by
  intro i _ μ x hx _
  have hij : i ≤ j := D.le_of_mem_of_eq_empty (D.mem_toDomSeq_Ω.1 hx) hj
  set m := min (D.toDomSeq.sc x) j with hm
  have hmj : m ≤ j := min_le_right _ _
  have him : i ≤ m := le_min ((D.toDomSeq.mem_iff x i).1 hx) hij
  have hb := h.form_le m hmj (μ, x) (by simp) (D.mem_layerOf_univ_min_sc j x)
  have hα : C.spacing m * ‖A' μ x‖ ≤ α₁' :=
    hb.trans ((mul_le_of_le_one_left (h₀ m hmj) (layerFactor_le_one hβ j m)).trans (h₁ m hmj))
  have hα' : 0 ≤ α₁' := (h₀ 0 (Nat.zero_le j)).trans (h₁ 0 (Nat.zero_le j))
  have h0 := C.spacing_pos 0
  have hmpos := C.spacing_pos m
  calc ‖(C.spacing 0 : ℂ) • A' μ x‖ = C.spacing 0 / C.spacing m * (C.spacing m * ‖A' μ x‖) := by
        rw [norm_ofReal_smul h0.le]
        field_simp
    _ ≤ C.spacing 0 / C.spacing m * α₁' := mul_le_mul_of_nonneg_left hα (by positivity)
    _ ≤ C.spacing 0 / C.spacing i * α₁' :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h0.le (C.spacing_pos i)
          (C.spacing_monotone him)) hα'
    _ = α₁' / (D.toDomSeq.L : ℝ) ^ i := by
        rw [Scales.spacing_div_spacing, DomainSeq.toDomSeq_L, Nat.cast_zero, zero_sub,
          _root_.zpow_neg, zpow_natCast, div_eq_inv_mul]

/-- **A pair of several scales on the whole torus has the gauges of the cubes of the classes in
upstream's encoding** (Core, `def:pair-space-layers`(ii) against `def:regular-pairs`(ii)): on every
lifted cube of the class of an index `i ≤ j` (`LiftCube e_M i (20 M a_i)`) the real part has a gauge
`U^v = e^{i a₀ A}` with `a_i ‖A‖_∞, a_i² ‖∇_{id} A‖_∞ ≤ (s_□/a_i) B_r r_i`, `r_i` the radius of the
gauges of the bounds (`α_{0,i}` for the space of several scales).  For `i < j` this is
the condition on the cubes of the class, for `i = j` that on the cubes of the scale `j` in `Ω_j`.
These are the cubes of the class, not of the wide class of upstream's `Blocks.DomSeq.RegWide`
(`regWide_iff_hasGaugeOn`). -/
theorem IsLayerPairRep.hasGaugeOn_of_liftCube
    (h : IsLayerPairRep C G βd Br D.Ω j bd q U A' F) {i : ℕ} (hi : i ≤ j)
    {c : Fin 4 → ℤ} {s : ℕ} (hc : D.toDomSeq.LiftCube C.eM i (20 * C.L ^ C.eM * C.L ^ i) c s) :
    HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig (Blocks.Box c s) (C.spacing i)
      (s * C.spacing 0 / C.spacing i * Br * bd.box i) := by
  have hB := (D.isClassCube_cube_iff_liftCube i c s).2 hc
  have hsub : Blocks.Box c s ⊆
      {z | z ∈ (CoverBox.cube c s).sites ∧ ofs 0 z ∈ (univ : Finset (Site C.size))} :=
    fun z hz ↦ ⟨hz, mem_univ _⟩
  rcases hi.lt_or_eq with hi | rfl
  · have := h.box_class i hi _ hB
    rw [CoverBox.side_cube] at this
    exact this.mono hsub
  · have := h.box_top _ hB.1 fun z hz ↦ (mem_sdiff.1 (hB.2.1 z hz)).1
    rw [CoverBox.side_cube] at this
    exact this.mono hsub

/-- **The gauges on the cubes of the classes of every index** (`hasGaugeOn_of_liftCube`), for a
sequence of domains with `Ω_{j+1} = ∅`: there is no cube of the class of an index `i > j`. -/
theorem IsLayerPairRep.hasGaugeOn_of_liftCube_of_empty
    (h : IsLayerPairRep C G βd Br D.Ω j bd q U A' F) (hj : D.Ω (j + 1) = ∅) {i : ℕ}
    {c : Fin 4 → ℤ} {s : ℕ} (hc : D.toDomSeq.LiftCube C.eM i (20 * C.L ^ C.eM * C.L ^ i) c s) :
    HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig (Blocks.Box c s) (C.spacing i)
      (s * C.spacing 0 / C.spacing i * Br * bd.box i) := by
  obtain ⟨z, -, hz, -⟩ := hc.2.2.2.2.2
  exact h.hasGaugeOn_of_liftCube (D.le_of_mem_of_eq_empty hz hj) hc

/-- **A pair of several scales on the whole torus is of the size `γ` in divergence form on every
domain** (Core, `def:pair-space-layers`(i), with the counting of the pairs of
`def:evaluation-pairs`(E4), against `def:regular-pairs`(v)): for a sequence of domains with
`Ω_{j+1} = ∅`, `β ≥ 0` (so that `c_{j,n} ≤ 1`), `β_d ≥ 0` and radii `0 ≤ α_{0,n} ≤ γ`, the five
numbers of `eq:local-divergence-size` of the forms, at the spacing `a_i`, with the suprema over
`Ω_i` and the Hölder seminorms over the pairs with their first site in `Ω_i`, are at most `γ`, for
every `i`.  With `IsLayerPairRep.forms` this is the condition (v) of `def:regular-pairs` on the
second entry, with the constant `γ` (and with the pairs of (v) restricted to their first site in
`Ω_i`, which is more).  A site `x` of `Ω_i` lies in the layer `n = min(j(x), j) ≥ i`, and a bound at
the scale `a_n` is one at the smaller scale `a_i`. -/
theorem IsLayerPairRep.isOfSizeOn_Ω
    (h : IsLayerPairRep C G βd Br D.Ω j (LayerBounds.ofRadii β j α₀ α₁) q U A' F)
    (hβ : 0 ≤ β) (hβd : 0 ≤ βd) (hj : D.Ω (j + 1) = ∅) {γ : ℝ} (h₀ : ∀ m ≤ j, 0 ≤ α₀ m)
    (hγ : ∀ m ≤ j, α₀ m ≤ γ) (i : ℕ) :
    F.IsOfSizeOn (U.extend 1).toConfig univ (D.Ω i) i βd γ := by
  refine SecondEntryForms.IsOfSizeOn.of_forall_mem fun x hx ↦ ?_
  set m := min (D.toDomSeq.sc x) j
  have hmj : m ≤ j := min_le_right _ _
  have him : i ≤ m :=
    le_min ((D.toDomSeq.mem_iff x i).1 hx) (D.le_of_mem_of_eq_empty hx hj)
  have hγ0 : 0 ≤ γ := (h₀ 0 (Nat.zero_le j)).trans (hγ 0 (Nat.zero_le j))
  have hcγ : layerFactor β j m * α₀ m ≤ γ :=
    (mul_le_of_le_one_left (h₀ m hmj) (layerFactor_le_one hβ j m)).trans (hγ m hmj)
  have hr : (C.spacing i / C.spacing m) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg (C.spacing_pos i).le (C.spacing_pos m).le)
      ((div_le_one (C.spacing_pos m)).2 (C.spacing_monotone him))
  exact ⟨_, D.mem_layerOf_univ_min_sc j x, (((h.size m hmj).mono_const hcγ).of_scale_le him hγ0
    hβd).mono_const (mul_le_of_le_one_left hγ0 hr)⟩

end LayerPairs

end WilsonLoop

end CoreLean
