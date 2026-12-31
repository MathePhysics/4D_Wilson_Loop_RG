module

public import CoreLean.WilsonLoop.Core.CellDirections
public import CoreLean.WilsonLoop.Core.CellGaugeContinuation

/-!
# The value in the simultaneous chart

Core `lem:cell-smooth`. Restrict the reading on the original box to the term's
domain. Use the smaller box to estimate its gauge transform, preserving the
actual second entry even at the boundary of the smaller box.

## Main definitions

`cellReading` evaluates the transformed pair. `RegularFamily.cellJet` is the quadratic
term for the curvature `gaugeCurvature`. The coefficient `cellTaylorConst` bounds
the error at a given chart radius.

## Main statements

`RegularFamily.IsRegular.norm_cellReading_sub_jet_le` bounds the Taylor error.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedSmallField

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Half the affine second derivative of one summand of `lem:cell-energy`. -/
def RegularFamily.cellJet {π c : CubeGrid n} (E : RegularFamily N π c) (a : ℝ)
    (hG : G.LieInput) (o : Site n) (F : Fin 4 → Fin 4 → Mat)
    (z : c.Idx) (X : Finset π.Idx) : ℂ :=
  (2 : ℂ)⁻¹ • iteratedDeriv 2 (fun t : ℝ ↦ E X (PairOn.ofCurrent (a : ℂ) hG
    (π.unionSites X) (expMul (a : ℂ) ((t : ℂ) • constCurvatureForm a o F) 1)) z) 0

/-- The curvature of the linear gauge in `lem:cell-smooth`, independent of the domain. -/
def gaugeCurvature (a : ℝ) (o : Site n) (A : Form1 N n) : Fin 4 → Fin 4 → Mat :=
  cellCurvature a o (cellGaugeForm a o A)

section Reading

variable {S : Scales} {j R : ℕ} {o : Site S.size} {Y Q : Finset (Site S.size)}
    {q : PairOn N Y} {u : Site S.size → G.carrier} {A : Form1 N S.size}
    {F : SecondEntryForms N S.size} {βd h t β D : ℝ}

/-- The transformed, restricted reading, including the boundary convention
of `eq:cell-smooth`. -/
def cellReading (a : ℝ) (o : Site n) {Y Q : Finset (Site n)} (hQ : Q ⊆ Y)
    (q : PairOn N Y) (u : Site n → G.carrier) (A : Form1 N n) : PairOn N Q :=
  ((q.gauge fun x ↦ u x).interiorPart.restrict hQ).gauge
    (linGauge a (fun i ↦ A i o) (crdAt o))

/-- The actual chart value on a near domain in `lem:cell-smooth`. The
divergence identity is used only at its interior bonds. -/
theorem IsSmoothPairRep.cellReading_chart (H : IsSmoothPairRep j βd h t β q u A F)
    (hG : G.LieInput) (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < S.size)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : h * t ≤ 1 / 1024) (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    (hD : 1 ≤ D) (hd : (4 * R : ℝ) / S.L ^ j ≤ D)
    (hb : βd ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) βd)
    (hY : siteBox o R ⊆ Y) (hQ : Q ⊆ siteBox o R) :
    ∃ (U V W : CellPairIdx S.size → G.lieCSubmodule hG) (l : Site S.size → G.lieCSubmodule hG),
      U = pairGradient l + (V + W) ∧
      CellSize S Q j βd (cellFirstSize D h t) U ∧
      CellSize S Q j βd (cellFirstSize D h t) V ∧
      CellSize S Q j βd (cellRestSize D h t β) W ∧
      pairExp hG Q U = cellReading (S.spacing 0) o (hQ.trans hY) q u A ∧
      (∀ b : bondsIn Q, (V (.inl b.val)).val = (S.spacing 0 : ℂ) •
        constCurvatureForm (S.spacing 0) o (gaugeCurvature (S.spacing 0) o A) b.1.1 b.1.2) ∧
      ∀ b : bondsIn Q, V (.inr b.val) = 0 := by
  have H' := H.restrict hY
  let J := (cellReading (S.spacing 0) o (hQ.trans hY) q u A).J
  have ho (i : Fin 4) : (i, o) ∈ bondsIn (siteBox o R) :=
    mem_bondsIn.mpr ⟨self_mem_siteBox _ _, mem_siteBox.mpr ((dinf_add_unit _ i).trans
      (by omega))⟩
  have hc (i : Fin 4) := H'.A_mem _ (ho i)
  have hm (b : bondsIn Q) : J b ∈ G.lieC := by
    refine GaugeGroup.Ad_mem_lieC hG (Subgroup.subset_closure ⟨_, ?_, rfl⟩)
      (H.interiorPart_J_mem hG ⟨_, bondsIn_mono (hQ.trans hY) b.property⟩)
    exact (G.lieCSubmodule hG).sum_mem fun ν _ ↦ (G.lieCSubmodule hG).smul_mem _ (hc ν)
  obtain ⟨hf, hsize⟩ := H'.cellGauge_second hG hr hR hh ht hb hβ.2 hs hc
    (fun i ↦ (H'.norm_A_le _ (ho i)).trans (by linarith [mul_nonneg hh.1.le ht.1]))
  have hJ : HasDivergenceSize G S 1 Q j βd
      (82 * (1 + (4 * R : ℝ) / S.L ^ j) * h ^ (2 + β) * t) J := by
    refine ⟨_, (hf.restrict hQ).congr_interior ?_, hsize.mono hQ hQ⟩
    intro b h
    unfold J cellReading
    simp only [PairOn.gauge_J, PairOn.restrict_J, PairOn.interiorPart,
      ite_eq_left (innerBondsIn_mono (hQ.trans hY) h)]
  obtain ⟨U, V, W, l, hl, hu, hv, hw, he₁, he₂, hv', hv₀⟩ :=
    H'.exists_cellDirections hr hR hh ht he hs hD hd hG ⟨hβ.1, hβ.2.trans hb.2⟩ hQ hm hJ
  refine ⟨U, V, W, l, hl, hu, hv, hw, ?_, hv', hv₀⟩
  ext b : 2
  · change expU (Complex.I • (U (.inl b.val)).val) = _
    rw [he₁, smul_smul, H'.expU_cellGaugeForm hr hR hh.1.le ht.1 he hs
      (bondsIn_mono hQ b.property)]
    unfold cellReading
    rw [PairOn.gauge_U, PairOn.restrict_U]
    simp only [PairOn.interiorPart, H.U_eq]
  · exact he₂ b

end Reading

/-- The uniform constant from the Taylor estimate on the three axes. -/
def cellTaylorConst (δ : ℝ) : ℝ :=
  2 * (20000000 / δ) ^ 3 + 6 * (20000000 / δ) ^ 2

/-- The cubic and quadratic contributions to the Taylor bound (Core `lem:cell-smooth`). -/
theorem cellTaylorConst_eq (δ : ℝ) :
    cellTaylorConst δ = 2 * (20000000 / δ) ^ 3 + 6 * (20000000 / δ) ^ 2 := rfl

/-- The Taylor constant of Core `lem:cell-smooth` is nonnegative on nonnegative radii. -/
theorem cellTaylorConst_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ cellTaylorConst δ := by
  rw [cellTaylorConst_eq]
  positivity

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {C : CubeSystem} {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L}
    {j R : ℕ} {hj : j ≤ C.k} {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
    {α₀ α₁ E₀ κ δ D h t β : ℝ} {X : Finset (C.pi j hj).Idx} {z : (C.cells j hj).Idx}

/-- Core `lem:cell-smooth`. The transformed reading differs from the affine
second derivative by the required error, with the exponential of this domain. -/
theorem RegularFamily.IsRegular.norm_cellReading_sub_jet_le
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ C.L) (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hδ : 0 < δ) (hm : IsCellRadius P j α₀ α₁ δ) (hE₀ : 0 ≤ E₀)
    (hX : X ∈ Cubes.domains (C.pi j hj).num)
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    {o : Site C.size} {Y : Finset (Site C.size)} {q : PairOn N Y} {u : Site C.size → G.carrier}
    {A : Form1 N C.size} {F : SecondEntryForms N C.size}
    (H : IsSmoothPairRep j P.βd h t β q u A F)
    (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < C.size)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (he : h * t ≤ 1 / 1024) (hs : (4 * R : ℝ) / C.L ^ j * (h * t) ≤ 1 / 512)
    (hD : 1 ≤ D) (hd : (4 * R : ℝ) / C.L ^ j ≤ D)
    (hβ : β ∈ Set.Icc (0 : ℝ) P.βd) (hp : cellFirstSize D h t / δ ≤ 1 / 2)
    (hY : siteBox o R ⊆ Y) (hQ : (C.pi j hj).unionSites X ⊆ siteBox o R) :
    ‖E X (cellReading (C.spacing 0) o (hQ.trans hY) q u A) z - E X .trivial z -
      E.cellJet (C.spacing 0) P.setting.hG o (gaugeCurvature (C.spacing 0) o A) z X‖ ≤
      cellTaylorConst δ * (E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) * D ^ 4 *
        h ^ (4 + β) := by
  obtain ⟨U, V, W, l, hl, hu, hv, hw, heq, hv', hv₀⟩ :=
    H.cellReading_chart P.setting.hG hr hR hh ⟨ht.1.le, ht.2⟩ he hs hD hd
      ⟨P.βd_pos.le, P.βd_lt_one.le⟩ hβ hY hQ
  have hf := (cellAffine_mem P.setting.hG hr (fun b hb ↦
    (H.restrict hY).cellGaugeForm_mem P.setting.hG hr hh.1.le ht.1.le he hs hb)
      (C.spacing 0)).2.2
  have hQ' : (C.pi j hj).unionSites X ⊆ siteBox o (C.size / 4) :=
    fun x hx ↦ mem_siteBox.mpr ((mem_siteBox.mp (hQ hx)).trans (by omega))
  have ha := hE.iteratedDeriv_affine_eq hsimple hL hP₀ hP hα₀ hα₁ hX hz
    (by omega) hQ' (F := gaugeCurvature (C.spacing 0) o A) hf V hv' hv₀
  have h₀ : pairExp P.setting.hG ((C.pi j hj).unionSites X) 0 = (.trivial : PairOn N _) := by
    ext b : 2 <;> simp [pairExp, PairOn.trivial]
  have hk := hE.norm_pairTerm_sub_le_of_cellSize hsimple hL hP₀ hP hα₀ hα₁ hX hz hδ hm
    hl hu hv hw (cellFirstSize_pos (zero_lt_one.trans_le hD) hh.1 ht.1)
    (cellRestSize_pos (zero_lt_one.trans_le hD) hh.1 ht.1) hp
  rw [cellJet, ha, ← heq, ← h₀, cellTaylorConst_eq]
  refine hk.trans ?_
  have hfirst : cellFirstSize D h t / δ ≤ 20000000 / δ * D * h ^ 2 * t := by
    rw [cellFirstSize_eq]
    exact le_of_eq (by ring)
  refine cell_cross_terms_le (K := 20000000 / δ) hD (by positivity) (by positivity) hh
    ⟨ht.1.le, ht.2⟩ ⟨hβ.1, hβ.2.trans P.βd_lt_one.le⟩
    (div_nonneg (cellRestSize_nonneg hh.1.le ht.1.le) hδ.le) hfirst hfirst ?_
  rw [cellRestSize_eq]
  exact le_of_eq (by ring)

end CoreLean.WilsonLoop
