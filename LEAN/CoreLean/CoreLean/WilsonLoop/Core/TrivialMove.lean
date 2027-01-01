module

public import CoreLean.WilsonLoop.Core.CurrentRemainderOn
public import CoreLean.WilsonLoop.Core.LocalBoxGauge
public import CoreLean.WilsonLoop.Core.WalkMoveGauge
public import CoreLean.WilsonLoop.Core.WalkSupports
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible

/-!
# The move from the trivial configuration to a regular field on one cube

Core, `BALABAN_CORE.tex`, the proof of `prop:lumped-real`, the kernels (K5), "replacing the field by zero": in the gauge of a cube (`exists_boxGauge_on`) a regular gauge field `F` is `e^{ia₀A}` with a small form `A`, and the quadruples of `e^{ia₀zA}` form a move (`exists_walkMove_form` at the gauge field `1`) from
`(1, 0, 0, 0)` to the transform of the quadruple of `F`, on every set of a walk in the cube.

* `exists_trivialMove`: the move, with the cost `2C₁α/c`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks DomainSeq SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The form and its differences about the trivial configuration, read on a lattice of the same size. -/
private theorem diffs_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : ℂ) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    Form1.cast h A μ (x.cast h) = A μ x ∧ Dfw a (RelativeAverage.oneC : Config N n') ν (Form1.cast h A μ) (x.cast h) = Dfw a (1 : Config N n) ν (A μ) x ∧
      Ds2 a (RelativeAverage.oneC : Config N n') (D1 a RelativeAverage.oneC (Form1.cast h A)) μ (x.cast h) = Ds2 a (1 : Config N n) (D1 a 1 A) μ x := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- The moved trivial configuration and a gauge transform, read on a lattice of the same size. -/
private theorem configs_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : ℂ) (A : Form1 N n) (V : Config N n) (u : Site n → GLN) (ν : Fin 4) (y : Site n) :
    AverageHolo.moveC (RelativeAverage.oneC : Config N n') (a • Form1.cast h A) ν (y.cast h) = expU (Complex.I • (a • A ν y)) * 1 ∧
      (V.cast h).gauge (fun z => u (z.cast h.symm)) ν (y.cast h) = V.gauge u ν y := by
  subst h
  exact ⟨rfl, rfl⟩

variable {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The move from the trivial configuration** (Core, the proof of `prop:lumped-real`, the kernels (K5)). Let `□` be a cube of side `q ≤ 104 M a_n`, and let the gauge field `F` be regular with the constant `α ≤ c₁` on a set `Y ⊆ Ω_n` which contains the points within the distance `22 M a_n` of `□`. There is a gauge
transformation `u` with values in `G` such that, for every set `X` at the distance `3 M a_n` from the complement of `□`, a move of the cost `2C₁α/c` leads from the quadruple `(1, 0, 0, 0)` to the transform by `u` of the quadruple of `F`. -/
theorem exists_trivialMove (hG : G.LieInput) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ m₁ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
    ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 27 ≤ R → ∀ {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ →
      10 * D.toSeqDom.L ^ D.toSeqDom.mM < D.toSeqDom.L ^ D.toSeqDom.mT →
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD), 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < f.cGam' → f.cGam' ≤ f.cGam → f.cGam ≤ f.cE → f.cE ≤ f.ccube → f.ccube ≤ 1 / 48 → 0 < γ → 0 < f.β → f.β < 1 →
    ∀ (_ : e + n ≤ S.mT + S.k) {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₁ →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (f.cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) → C₁ * α < c →
    ∀ {x₀ : Site S.size} {q : ℕ}, 0 < q → q ≤ 104 * (S.L ^ e * S.L ^ n) → q + S.L ^ n ≤ S.size → ∀ {Y : Finset (Site S.size)}, Y ⊆ D.Ω n →
      (∀ y ∈ Cubes.box x₀ fun _ ↦ q, ∀ z ∉ Y, 22 * (S.L ^ e * S.L ^ n) < dinf y z) → SupportField.restrict Y F ∈ regularFields D Y hG α →
    ∃ u : Site (SequenceAverages.N0 D.toSeqDom) → GLN, (∀ x, u x ∈ G.carrier) ∧ ∀ X : Set (Site (SequenceAverages.N0 D.toSeqDom)),
      (∀ x : Site S.size, x.cast D.size_eq_N0 ∈ X → ∀ z ∉ Cubes.box x₀ fun _ ↦ q, 3 * S.L ^ (e + n) ≤ dinf x z) →
      WalkMove A.hD f.RW hG (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) X ⟨RelativeAverage.oneC, 0, 0, 0⟩
        ((⟨F.toConfig.cast D.size_eq_N0, 0, 0, current (aC D.toSeqDom) hG (F.toConfig.cast D.size_eq_N0)⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N).gauge u) (2 / (c / (C₁ * α))) := by
  classical
  obtain ⟨c5', B2', m₁, hc5, hB2, HW⟩ := exists_walkMove_form (N := N) G hG G.isClosed_mats G.isConnected_carrier (SeqDom.torus L hLo (by omega)) hL28
  obtain ⟨e₀, B₀, H⟩ := exists_boxGauge_on (G := G) hG (L := L) (by omega)
  refine ⟨m₁, e₀, fun e he₀ => ?_⟩
  obtain ⟨c₁, B, B', hc₁, hB, -, Hb⟩ := H e he₀
  refine ⟨c₁, B + 1, hc₁, by linarith only [hB], ?_⟩
  intro S hSL he R _ D hR n hn hΩ hmT rM f mw hmw hC γ CD ΩD _ A h126 hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg F α hα hαc c hc hCc x₀ q hq hq' hqS Y hY hbox hF
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  obtain ⟨v, Af, h⟩ := Hb hSL D le_rfl hR hnk hq hq' hqS hY hbox hα.le hαc hF
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Cubes.box x₀ fun _ ↦ q := ⟨_, rfl⟩
  rw [← hΛ] at h ⊢
  have hfr := h.isBoxFrame (1 / 2) (by norm_num) (by norm_num)
  have hs4 : 4 ≤ S.L ^ (e + n) := by
    have h1 : (20 + 2 * f.RW) * S.L * S.L ^ mw ≤ S.L ^ e := A.size
    have h2 : 20 * 1 * 1 ≤ (20 + 2 * f.RW) * S.L * S.L ^ mw := Nat.mul_le_mul (Nat.mul_le_mul (by omega) S.L_pos) (pow_pos S.L_pos _)
    have h3 : S.L ^ e ≤ S.L ^ (e + n) := Nat.pow_le_pow_right S.L_pos (by omega)
    omega
  have hΛY : Λ ⊆ Y := fun y hy => by
    by_contra hy'
    have h1 := hbox y (hΛ ▸ hy) y hy'
    rw [dinf_self] at h1
    omega
  -- the form and the gauge transformation on the torus
  obtain ⟨Hc, hHc⟩ : ∃ Hc : Form1 N S.size, Hc = fun μ x => if (μ, x) ∈ bondsIn Λ then Af μ x else 0 := ⟨_, rfl⟩
  have hHA : EqOnBondsIn Λ Hc Af := fun b hb => by rw [hHc]; exact ite_eq_left hb
  obtain ⟨u', hu'⟩ : ∃ u' : Site S.size → GLN, u' = fun x => if x ∈ Λ then v x else 1 := ⟨_, rfl⟩
  have hu'G : ∀ x, u' x ∈ G.carrier := fun x => by
    rw [hu']
    beta_reduce
    split_ifs with hx
    · exact hfr.gauge_mem x hx
    · exact G.carrier.one_mem
  refine ⟨fun x => u' (x.cast D.size_eq_N0.symm), fun x => hu'G _, fun X hX => ?_⟩
  have ha : (aC D.toSeqDom : ℂ) = ((S.spacing 0 : ℝ) : ℂ) := by rw [aC, D.a0_toSeqDom]
  have hsp : sp D.toSeqDom.L D.toSeqDom.k n = S.spacing n := S.sp_eq_spacing n
  have hsn : 0 ≤ S.spacing n := (S.spacing_pos n).le
  -- the support of the walk
  obtain ⟨C, hCd⟩ : ∃ C, C = D.meetingCubes hg X := ⟨_, rfl⟩
  have hXC : ∀ x : Site S.size, x.cast D.size_eq_N0 ∈ X → x ∈ (S.grid (e + n) hg).unionSites C := fun x hx =>
    mem_unionSites.2 (hCd ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩)
  have hside : (S.grid (e + n) hg).side = S.L ^ (e + n) := rfl
  obtain ⟨W, hWd⟩ : ∃ W, W = (S.grid (e + n) hg).unionSites (Cubes.enlarge C) := ⟨_, rfl⟩
  -- the sites near a point of the cubes of the walk
  have hCW : ∀ y ∈ (S.grid (e + n) hg).unionSites C, ∀ x : Site S.size, dinf y x ≤ 2 → x ∈ W := fun y hy x hx => by
    by_contra hxW
    have h6 := (S.grid (e + n) hg).distGE_unionSites (r := 1) (X := C) (Y := (Cubes.enlarge C)ᶜ) (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) y hy x
      (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => hxW (hWd ▸ mem_unionSites.2 h7)))
    rw [one_mul, hside] at h6
    omega
  have hWΛ : ∀ x ∈ W, ∀ z ∉ Λ, S.L ^ (e + n) ≤ dinf x z := fun x hx z hz => by
    obtain ⟨c₀, hc₀, hcx⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 (hWd ▸ hx))
    obtain ⟨-, p, hp, rfl⟩ := Finset.mem_filter.1 (hCd ▸ hc₀)
    have h1 := dinf_le_of_near (g := S.grid (e + n) hg) (r := 1) hcx
    rw [hside] at h1
    have h2 := hX p hp z hz
    have h3 := dinf_triangle p x z
    omega
  have hin : ∀ x ∈ W, ∀ x', dinf x x' ≤ 3 → x' ∈ Λ := fun x hx x' h1 => by
    by_contra h2
    have h3 := hWΛ x hx x' h2
    omega
  have hunit : ∀ (x : Site S.size) (μ : Fin 4), dinf x (x + unit _ μ) ≤ 1 ∧ dinf x (x - unit _ μ) ≤ 1 := fun x μ => by
    have h1 : ∀ y : Site S.size, dinf y (y + unit _ μ) ≤ 1 := fun y => by simpa only [one_smul] using RetainedSmallField.dinf_add_nsmul_unit_le y 1 μ
    refine ⟨h1 x, ?_⟩
    have h2 := h1 (x - unit _ μ)
    rwa [sub_add_cancel, dinf_comm] at h2
  have d0 : ∀ x : Site S.size, dinf x x ≤ 2 := fun x => by rw [dinf_self]; omega
  have d1 : ∀ (x : Site S.size) ν, dinf x (x + unit _ ν) ≤ 2 := fun x ν => (hunit x ν).1.trans (by omega)
  have d2 : ∀ (x : Site S.size) ν, dinf x (x - unit _ ν) ≤ 2 := fun x ν => (hunit x ν).2.trans (by omega)
  have d3 : ∀ (x : Site S.size) ν ρ, dinf x (x + unit _ ν + unit _ ρ) ≤ 2 := fun x ν ρ => (dinf_triangle _ (x + unit _ ν) _).trans (Nat.add_le_add (hunit x ν).1 (hunit _ ρ).1)
  have d4 : ∀ (x : Site S.size) ν ρ, dinf x (x - unit _ ν + unit _ ρ) ≤ 2 := fun x ν ρ => (dinf_triangle _ (x - unit _ ν) _).trans (Nat.add_le_add (hunit x ν).2 (hunit _ ρ).1)
  have h23 : (2 : ℕ) ≤ 3 := by omega
  -- the bounds of the form on `W`
  have hBα : B * α ≤ (B + 1) * α := mul_le_mul_of_nonneg_right (by linarith only) hα.le
  have hb1 : ∀ x ∈ W, ∀ μ, S.spacing n * ‖Hc μ x‖ ≤ (B + 1) * α := fun x hx μ => by
    have hb : (μ, x) ∈ bondsIn Λ := mem_bondsIn.2 ⟨hin x hx x ((d0 x).trans h23), hin x hx _ ((d1 x μ).trans h23)⟩
    rw [hHA (μ, x) hb]
    exact (h.norm_le _ hb).trans hBα
  have hb2 : ∀ x ∈ W, ∀ μ ν, S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) (1 : Config N S.size) ν (Hc μ) x‖ ≤ (B + 1) * α := fun x hx μ ν => by
    have hi : IsInnerSite Λ x := fun ν => ⟨mem_bondsIn.2 ⟨hin x hx x ((d0 x).trans h23), hin x hx _ ((d1 x ν).trans h23)⟩,
      fun μ => mem_bondsIn.2 ⟨hin x hx _ ((d1 x μ).trans h23), hin x hx _ ((d3 x μ ν).trans h23)⟩⟩
    have e1 : Dfw (S.spacing 0 : ℂ) (1 : Config N S.size) ν (Hc μ) x = Dfw (S.spacing 0 : ℂ) (1 : Config N S.size) ν (Af μ) x := by
      simp only [Dfw, hHA (μ, x) (hi μ).1, hHA (μ, x + unit _ ν) ((hi μ).2 ν)]
    rw [e1]
    exact ((sq_mul_norm_gradU_le_unitNorm hsn (ν, μ)).trans (h.unitNorm_le x hi)).trans hBα
  have hb3 : ∀ x ∈ W, ∀ μ, S.spacing n ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) (1 : Config N S.size) (D1 (S.spacing 0 : ℂ) 1 Hc) μ x‖ ≤ (B + 1) * α := fun x hx μ => by
    have hb : (μ, x) ∈ innerBondsIn Λ := mem_innerBondsIn.2 fun ν _ => ⟨plaqCorners_subset_iff.2 ⟨hin x hx x ((d0 x).trans h23), hin x hx _ ((d1 x ν).trans h23), hin x hx _ ((d1 x μ).trans h23), hin x hx _ ((d3 x ν μ).trans h23)⟩,
      plaqCorners_subset_iff.2 ⟨hin x hx _ ((d2 x ν).trans h23), by rw [sub_add_cancel]; exact hin x hx x ((d0 x).trans h23), hin x hx _ ((d4 x ν μ).trans h23), by rw [sub_add_cancel]; exact hin x hx _ ((d1 x μ).trans h23)⟩⟩
    have e1 := _root_.CoreLean.WilsonLoop.SecondEntryForms.Ds2_congr_K (X := Λ) (S.spacing 0 : ℂ) (1 : Config N S.size) (K := D1 (S.spacing 0 : ℂ) 1 Af) (K' := D1 (S.spacing 0 : ℂ) 1 Hc)
      (fun y μ' ν' hy => D1_congr_of_eqOnBondsIn _ (fun _ _ => rfl) hHA hy) hb
    rw [show Ds2 (S.spacing 0 : ℂ) (1 : Config N S.size) (D1 (S.spacing 0 : ℂ) 1 Hc) μ x = _ from e1]
    exact (h.norm_Ds2_D1_le _ hb).trans hBα
  -- the interior bonds
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := ⟨_, rfl⟩
  have hY2 : ∀ y ∈ (S.grid (e + n) hg).unionSites C, ∀ x : Site S.size, dinf y x ≤ 2 → x.cast D.size_eq_N0 ∈ Z := fun y hy x hx => hZ ▸ ⟨x, hCW y hy x hx, rfl⟩
  have hXi : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond D.toSeqDom Z μ x := fun μ x' hx' _ => by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
    have hx := hXC x hx'
    have c1 : ∀ (y : Site S.size) (ν : Fin 4), y.cast D.size_eq_N0 + unit _ ν = (y + unit _ ν).cast D.size_eq_N0 := fun y ν => (Site.cast_add_unit _ y ν).symm
    have c2 : ∀ (y : Site S.size) (ν : Fin 4), y.cast D.size_eq_N0 - unit _ ν = (y - unit _ ν).cast D.size_eq_N0 := fun y ν => by
      rw [sub_eq_iff_eq_add, c1, sub_add_cancel]
    refine ⟨⟨hY2 x hx x (d0 x), by rw [c1]; exact hY2 x hx _ (d1 x μ)⟩, fun ν _ => ⟨⟨hY2 x hx x (d0 x), ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩⟩
    · rw [c1]; exact hY2 x hx _ (d1 x μ)
    · rw [c1]; exact hY2 x hx _ (d1 x ν)
    · rw [c1, c1]; exact hY2 x hx _ (d3 x μ ν)
    · rw [c2]; exact hY2 x hx _ (d2 x ν)
    · rw [c2, c1]; exact hY2 x hx _ (d4 x ν μ)
    · rw [c2, c1, sub_add_cancel]; exact hY2 x hx x (d0 x)
    · rw [c2, c1, c1, show x - unit _ ν + unit _ μ + unit _ ν = x + unit _ μ by abel]; exact hY2 x hx _ (d1 x μ)
  have hYf : fineSet D.toSeqDom (S.toTorus ((S.grid (e + n) hg).unionSites C)) = Site.cast D.size_eq_N0 '' (((S.grid (e + n) hg).unionSites C : Finset (Site S.size)) : Set (Site S.size)) := D.ef_preimage_toTorus _
  have hYW : fineSet D.toSeqDom (tilde D.toSeqDom (gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) n) (S.toTorus ((S.grid (e + n) hg).unionSites C))) = Z := by
    rw [D.gridSide_toSeqDom, hZ, hWd]; exact D.fineSet_tilde_toTorus hg _
  have hWn : ∀ x ∈ Z, x ∈ D.toSeqDom.toDomSeq.Ω n := by
    rw [hZ]
    rintro _ ⟨x, hx, rfl⟩
    refine D.toSeqDom.mem_toDomSeq_Ω.2 ?_
    rw [D.ef_eq_emb, Site.cast_symm_cast]
    exact D.emb_mem_toSeqDom_Ω.2 (hY (hΛY (hin x hx x ((d0 x).trans h23))))
  have hΩT : D.toSeqDom.Ω (n + 2) = ∅ := by
    show S.toTorus (D.Ω (n + 2)) = ∅
    rw [hΩ, Scales.toTorus_empty]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hlie : ∀ μ x, Hc μ x ∈ G.lie := fun μ x => by
    rw [hHc]
    beta_reduce
    split_ifs with hb
    · exact hfr.form_mem _ hb
    · exact G.zero_mem_lie
  have HW' := HW D.toSeqDom n hSL (Nat.lt_of_succ_le hn) hΩT hmT mw f.RW hmw A.size (by rw [show D.toSeqDom.L = S.L from rfl]; exact h126) hC A.hM A.hR A.hD f.ccube f.cE f.cGam f.cGam' γ f.β f.RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1
    (S.toTorus ((S.grid (e + n) hg).unionSites C)) (by rw [D.gridSide_toSeqDom]; exact (D.isCubeUnion_toTorus_iff hg).2 (isUnion_unionSites _)) (by rw [hYW]; exact hWn) Set.univ
    (isWalkSupport_univ _ _ _ _ _)
  simp only [latSupport_univ, Set.inter_univ] at HW'
  obtain ⟨-, hmove⟩ := HW' Z
    (by rintro y hy; obtain ⟨x, hx, rfl⟩ := hYf.subset hy.1; exact hY2 x hx x (d0 x)) (by rw [hYW]) RelativeAverage.oneC (Form1.cast D.size_eq_N0 Hc) 0 ((B + 1) * α) le_rfl (mul_pos (by linarith only [hB]) hα)
    (fun _ _ => G.carrier.one_mem) (fun μ x => G.lie_subset_lieC (Form1.cast_apply_mem D.size_eq_N0 hlie μ x))
    (fun μ ν x _ _ => by rw [plaq_oneC, Units.val_one, sub_self, zero_mul]; exact (show hs (0 : Mat) = 0 by simp [hs, hs2, ntr]).le)
    (fun μ x _ => by rw [current_oneC]; show _ * ‖(0 : Mat)‖ ≤ 0; rw [norm_zero, mul_zero])
    (fun x hx μ => by
      rw [hZ] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hsp, (diffs_cast D.size_eq_N0 (aC D.toSeqDom) Hc μ μ y).1]
      exact hb1 y hy μ)
    (fun x hx μ ν => by
      rw [hZ] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hsp, (diffs_cast D.size_eq_N0 (aC D.toSeqDom) Hc μ ν y).2.1, ha]
      exact hb2 y hy μ ν)
    (fun μ x hx => by
      have hx1 := hx.1.1
      rw [hZ] at hx1
      obtain ⟨y, hy, rfl⟩ := hx1
      rw [hsp, (diffs_cast D.size_eq_N0 (aC D.toSeqDom) Hc μ μ y).2.2, ha]
      exact hb3 y hy μ)
    (by simp only [mul_zero]; exact hc5.le) (by simp only [mul_zero]; positivity) (by simp only [mul_zero]; exact hγ.le) (by positivity) c hc hCc A.loc X
    (fun x' hx' => by obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'; rw [hYf]; exact ⟨x, hXC x hx', rfl⟩) hXi
  -- the moved configuration is the gauge transform of the field on the bonds of `Z`
  have hag : ∀ ν y, y ∈ Z → y + unit _ ν ∈ Z → ((F.toConfig.cast D.size_eq_N0).gauge fun x => u' (x.cast D.size_eq_N0.symm)) ν y =
      AverageHolo.moveC RelativeAverage.oneC (aC D.toSeqDom • Form1.cast D.size_eq_N0 Hc) ν y := fun ν y' hy' _ => by
    rw [hZ] at hy'
    obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨e1, e2⟩ := configs_cast D.size_eq_N0 (aC D.toSeqDom) Hc F.toConfig u' ν y
    have hb : (ν, y) ∈ bondsIn Λ := mem_bondsIn.2 ⟨hin y hy y ((d0 y).trans h23), hin y hy _ ((d1 y ν).trans h23)⟩
    rw [e1, e2, ha, hHA (ν, y) hb, mul_one, smul_smul, ← hfr.gauge_eq _ hb]
    simp only [Config.gauge, hu', ite_eq_left (mem_bondsIn.1 hb).1, ite_eq_left (mem_bondsIn.1 hb).2]
  refine hmove.congr A.loc ⟨fun _ _ => rfl, fun μ x _ _ => ⟨rfl, ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩ ⟨fun x _ => ?_, fun μ x hx hx' => ⟨hag μ x (hXi μ x hx hx').1.1 (hXi μ x hx hx').1.2, ?_⟩, fun μ ν x _ _ _ _ => ?_⟩
  · show (0 : Mat) = current (aC D.toSeqDom) hG RelativeAverage.oneC μ x
    rw [current_oneC]; rfl
  · show Ad _ (0 : Mat) = 0
    simp only [Ad, mul_zero, zero_mul]
  · refine Eq.trans ?_ (current_eq_of_interior D.toSeqDom hG hag (hXi μ x hx hx'))
    rw [current_gauge_of_mem_carrier (aC D.toSeqDom) hG _ fun x => hu'G _]
    rfl
  · show Ad _ (0 : Mat) = 0
    simp only [Ad, mul_zero, zero_mul]

end CoreLean.WilsonLoop

end
