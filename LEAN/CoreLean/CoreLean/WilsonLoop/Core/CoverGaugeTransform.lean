module

public import CoreLean.WilsonLoop.Core.BoxFrameCover
public import CoreLean.WilsonLoop.Lattice.GField

/-!
# A covering gauge on a cube of the torus

* `IsCoverGauge.gauge_cubeLift_eq` and `IsCoverGauge.norm_gradU_cubeLift_le` carry the
  gauge equation and the first differences to a cube shorter than a period.
* `IsCoverGauge.exists_gaugeTransform_box` extends the lifted gauge by the identity off
  the cube and retains the bounds at the top scale.

The lift also reads the forward differences on the last face (Core `lem:box-gauge`,
`eq:box-gauge`, [WL] `lem:background-gauge`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.IsCoverGauge

open Blocks LatticePaths RetainedGauge Transports

variable {N : ℕ} {S : Scales} {G : GaugeGroup N} {n j q : ℕ} {K : ℝ} {P : Set CoverSite}
  {u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ} {x₀ : Site S.size}

/-- The gauge equation on bonds of the lifted cube (Core `eq:box-gauge`). -/
theorem gauge_cubeLift_eq {U : Config N S.size} (h : IsCoverGauge S G j K P U u A)
    (hq : q < S.size) (hlift : ∀ x ∈ Cubes.box x₀ (fun _ ↦ q), cubeLift x₀ x ∈ P)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn (Cubes.box x₀ fun _ ↦ q)) :
    U.gauge (u ∘ cubeLift x₀) b.1 b.2 =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 (cubeLift x₀ b.2)) := by
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  have hz' := hlift _ hx'
  rw [cubeLift_add_unit hq hx] at hz'
  have heq := h.gauge_eq b.1 _ (hlift _ hx) hz'
  rw [ofs_cubeLift, smul_smul] at heq
  rw [Config.gauge, Function.comp_apply, Function.comp_apply, cubeLift_add_unit hq hx]
  exact heq

/-- The first differences at every site, in units of any finer scale (Core `eq:box-gauge`). -/
theorem norm_gradU_cubeLift_le {U : Config N S.size} (h : IsCoverGauge S G j K P U u A)
    (hnj : n ≤ j) (hq : q < S.size) {x : Site S.size} (hx : x ∈ Cubes.box x₀ fun _ ↦ q)
    (hz : cubeLift x₀ x ∈ P) (i : Fin 4 × Fin 4) :
    S.spacing n ^ 2 *
      ‖gradU (S.spacing 0 : ℂ) 1 (fun μ y ↦ A μ (cubeLift x₀ y)) i x‖ ≤ K := by
  rw [gradU_comp_cubeLift A _ hq hx]
  refine le_trans ?_ ((h.bounds i.2 _ hz).2.1 i.1)
  have := S.spacing_pos n
  gcongr
  exact S.spacing_monotone hnj

/-- Read the supported covering gauge on the torus, extending the gauge by the identity
outside the cube ([WL] `eq:background-gauge`). -/
theorem exists_gaugeTransform_box {J : ℝ} {U : GField G S.size}
    {hG : G.LieInput} (hq : q < S.size)
    (hlift : ∀ x ∈ Cubes.box x₀ (fun _ ↦ q), cubeLift x₀ x ∈ P)
    (h : IsCoverGauge S G S.k K P U.toConfig u A)
    (hj : ∀ b ∈ bondsIn (Cubes.box x₀ fun _ ↦ q),
      ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ J) :
    ∃ (u : GaugeTransform G.carrier S.size) (A : Form1 N S.size),
      (∀ μ x, A μ x ∈ G.lie) ∧
      (∀ b ∈ bondsIn (Cubes.box x₀ fun _ ↦ q),
        (u • U).toConfig b.1 b.2 = expU (Complex.I • ((S.spacing 0 : ℂ) • A b.1 b.2)) ∧
        ‖A b.1 b.2‖ ≤ K ∧ ‖current (S.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ J) ∧
      ∀ x ∈ Cubes.box x₀ (fun _ ↦ q), ∀ i, ‖gradU (S.spacing 0 : ℂ) 1 A i x‖ ≤ K := by
  let Q := Cubes.box x₀ fun _ ↦ q
  let v : GaugeTransform G.carrier S.size := GaugeTransform.ofFun fun x ↦
    if hx : x ∈ Q then ⟨u (cubeLift x₀ x), h.gauge_mem _ (hlift x hx)⟩ else 1
  have hv (x) (hx : x ∈ Q) : (v x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = u (cubeLift x₀ x) := by
    simp [v, GaugeTransform.ofFun, hx]
  have hsp : S.spacing S.k = 1 := by simp [Scales.spacing]
  refine ⟨v, fun μ x ↦ A μ (cubeLift x₀ x), fun μ x ↦ h.form_mem _ _, ?_, ?_⟩
  · intro b hb
    obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
    refine ⟨?_, ?_, hj b hb⟩
    · rw [GField.toConfig_smul_eq_gauge, Config.gauge, hv _ hx, hv _ hx', smul_smul]
      exact h.gauge_cubeLift_eq hq hlift hb
    · simpa only [hsp, one_mul] using (h.bounds b.1 _ (hlift _ hx)).1
  · intro x hx i
    simpa only [hsp, one_pow, one_mul] using h.norm_gradU_cubeLift_le le_rfl hq hx (hlift x hx) i

end CoreLean.WilsonLoop.IsCoverGauge
