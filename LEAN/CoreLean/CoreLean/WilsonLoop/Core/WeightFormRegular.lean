module

public import CoreLean.WilsonLoop.Core.BackgroundGap
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.TrivialBackground
public import CoreLean.WilsonLoop.Core.TrivialMove
public import CoreLean.WilsonLoop.Core.WeightFormCubes

/-!
# The lower bound of the weight of a component at a regular field

Core, `BALABAN_CORE.tex`, the proof of `prop:lumped-real`, the kernels (K5): at a field which is regular near the component, and not only at the background of the step, the form `⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩` is at least `½γ₀ Σ |A_𝒳(b)|²`.

* `Cubes.mem_box_of_dinf_le`, `Cubes.dinf_le_of_mem_box`: a cube of side `T` in the concentric cube of side `11T`.
* `MinimiserConstants.exists_weightForm_lower`: the lower bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks DomainSeq SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid

/-! ### A cube in a larger one -/

/-- The points at the distance `5T` from a point of a cube of side `T` lie in the concentric cube of side `11T`. -/
theorem Cubes.mem_box_of_dinf_le {m : ℕ} [NeZero m] {T : ℕ} {s p z : Fin 4 → ZMod m} (hp : p - s ∈ Cubes.box 0 fun _ ↦ T) (hz : dinf p z ≤ 5 * T) :
    z ∈ Cubes.box (fun μ ↦ s μ - ((5 * T : ℕ) : ZMod m)) fun _ ↦ 11 * T := by
  refine Cubes.mem_box.2 fun μ ↦ ?_
  obtain ⟨k, hk₀, hk, hkp⟩ := Cubes.mem_arc_iff_exists_int.1 (Cubes.mem_box.1 hp μ)
  obtain ⟨e, he, hpz⟩ := Cubes.cd_sub_le_iff.1 ((cd_le_dinf p z μ).trans hz)
  refine Cubes.mem_arc_iff_exists_int.2 ⟨5 * T + k - e, by omega, by push_cast; omega, ?_⟩
  have h1 : p μ - s μ = 0 + (k : ZMod m) := hkp
  have h2 : p μ = s μ + k := by rw [zero_add] at h1; rw [← h1]; ring
  rw [h2] at hpz
  push_cast
  linear_combination (-1 : ZMod m) * hpz

/-- Two points of a cube of side `l` have a distance of at most `l`. -/
theorem Cubes.dinf_le_of_mem_box {m : ℕ} [NeZero m] {l : ℕ} {a p y : Fin 4 → ZMod m} (hp : p ∈ Cubes.box a fun _ ↦ l) (hy : y ∈ Cubes.box a fun _ ↦ l) : dinf p y ≤ l := by
  refine dinf_le_iff.2 fun μ ↦ ?_
  obtain ⟨k, hk₀, hk, hkp⟩ := Cubes.mem_arc_iff_exists_int.1 (Cubes.mem_box.1 hp μ)
  obtain ⟨k', hk₀', hk', hky⟩ := Cubes.mem_arc_iff_exists_int.1 (Cubes.mem_box.1 hy μ)
  refine Cubes.cd_sub_le_iff.2 ⟨k - k', by omega, ?_⟩
  rw [hkp, hky]
  push_cast
  ring

private theorem mem_box_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (T : ℕ) (p s : Site n) (hp : (p.cast h - s.cast h : Site n') ∈ Cubes.box 0 fun _ ↦ T) :
    p - s ∈ Cubes.box 0 fun _ ↦ T := by
  subst h
  exact hp

/-- A linear function is small for small arguments. -/
private theorem exists_mul_le (a : ℝ) {b : ℝ} (hb : 0 < b) : ∃ c > 0, ∀ α : ℝ, 0 < α → α ≤ c → a * α ≤ b := by
  refine ⟨b / (|a| + 1), by positivity, fun α hα h ↦ ?_⟩
  have h1 := (le_div_iff₀ (by positivity : 0 < |a| + 1)).1 h
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self a) hα.le
  linarith only [h1, h2, hα]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The error of the long walks and of the average over the translates is small for a large side `M = L^e`. -/
private theorem exists_long_small {Gf δI d b : ℝ} (hδI : 0 < δI) (hb : 0 < b) {L : ℕ} (hL : 2 ≤ L) :
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → Gf * (2 * Real.exp (-(δI / 8 * ((L : ℝ) ^ e - 2 * d))) + 32 / (δI * (L : ℝ) ^ e)) ≤ b := by
  have h1 : Filter.Tendsto (fun e : ℕ ↦ (L : ℝ) ^ e) Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)
  have h2 : Filter.Tendsto (fun x : ℝ ↦ Gf * (2 * Real.exp (-(δI / 8 * (x - 2 * d))) + 32 / (δI * x))) Filter.atTop (nhds (Gf * (2 * 0 + 0))) := by
    refine ((Filter.Tendsto.const_mul 2 ?_).add ?_).const_mul Gf
    · refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ((Filter.tendsto_atTop_add_const_right _ (-(2 * d)) Filter.tendsto_id).const_mul_atTop (by positivity))
    · exact Filter.Tendsto.const_div_atTop (Filter.tendsto_id.const_mul_atTop hδI) 32
  have h3 := (h2.comp h1).eventually (gt_mem_nhds (show Gf * (2 * 0 + 0) < b by simpa using hb))
  obtain ⟨e₀, h4⟩ := Filter.eventually_atTop.1 h3
  exact ⟨e₀, fun e he ↦ (h4 e he).le⟩

/-- **The lower bound of the form of a component at a regular field** (Core, the proof of `prop:lumped-real`, the kernels (K5)). Let `V` be a gauge field which is regular with the constant `α` and in the axial gauge on a set `Z ⊆ Ω_n` of sites. Let `Z` contain the supports of the walks which stay in the neighbourhood
`𝒳_Ω` of the component `𝒳` and the points at the distance `40 M a_n` from the outer bonds of `𝒳`, and let these bonds have the distance `12 M a_n` from the complement of `𝒳_Ω`. For `M` large and then `α` small, the form at the configurations `U_ι(V)` is at least `½γ₀ Σ_b |f(b)|²` for every function `f` on the outer
bonds of `𝒳` with values in the Lie algebra; the walks which stay in `𝒳_Ω` are admissible at these configurations. -/
theorem MinimiserConstants.exists_weightForm_lower (hr : G.IsLogRadius r) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L)
    (R₀ : SeqDom) (hR₀ : R₀.L = L) {rM : ℝ} (hrM : 0 < rM) :
    ∃ γ₀ > 0, ∀ F : ActNums, 0 ≤ F.γr → 0 < F.aw → 0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < F.β → F.β < 1 →
    ∃ mw₁ : ℕ, ∀ mw : ℕ, mw₁ ≤ mw → ∀ CD : ℝ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∀ γ : ℝ, 0 < γ → ∃ c₁ > 0,
    ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v → K.eM₁ ≤ S.mT + S.k → 27 ≤ R →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ → 10 * D.toSeqDom.L ^ D.toSeqDom.mM < D.toSeqDom.L ^ D.toSeqDom.mT →
    ∀ {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)]
      (A : ActStep hG rM F hn hmw hC ΩD γ CD) {r' : ℝ}, 0 < r' →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r' → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie) → rM ≤ r' / (16 * Lr (hS D.toSeqDom)) →
    ∀ (hg : e + n ≤ S.mT + S.k) {V : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₁ →
    ∀ {Sb : Set (Bd D.toSeqDom n)}, Sb ⊆ bStarO D.toSeqDom n → ∀ {κc : Type*} {comp : LBond (walkSeq D.toSeqDom n mw hmw hC) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom))} {X : κc} {Z : Finset (Site S.size)},
      Z ⊆ D.Ω n → SupportField.restrict Z V ∈ regularFields D Z P.hG α → (∀ x ∈ Z, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr V l x = 1) →
      (∀ ι, (A.outerω Sb ι).X ⊆ Yc X → D.walkSupport hg (A.outerω Sb ι).X ⊆ Z) →
      (∀ c, comp c = X → c ∈ A.outerSet Sb → (∀ x : Site S.size, dinf (cm c) (x.cast D.size_eq_N0) ≤ 40 * S.L ^ (e + n) → x ∈ Z) ∧ ∀ x ∉ Yc X, 12 * S.L ^ (e + n) ≤ dinf (cm c) x) →
    (∀ ι, (A.outerω Sb ι).X ⊆ Yc X → WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X
      (⟨D.walkField P hn hg V (A.outerω Sb ι).X, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (D.walkField P hn hg V (A.outerω Sb ι).X)⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N)) ∧
    ∀ {f : LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat}, (∀ c, f c ∈ G.lie) → (∀ c, comp c ≠ X → f c = 0) → (∀ c ∉ A.outerSet Sb, f c = 0) →
      1 / 2 * γ₀ * ∑ c, hs2 (f c) ≤ (A.weightForm Sb comp Yc (fun ι => (⟨D.walkField P hn hg V (A.outerω Sb ι).X, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (D.walkField P hn hg V (A.outerω Sb ι).X)⟩ :
        Quad (walkSeq D.toSeqDom n mw hmw hC) N)) f).re := by
  obtain ⟨γ₀, hγ₀, HB⟩ := exists_trivial_background hG hGc hconn R₀ (hR₀ ▸ hL28) hrM
  obtain ⟨m₁, e₁, HT⟩ := exists_trivialMove (G := G) hG L hL28 hLo
  obtain ⟨c5', B2', m₂, hc5, hB2, HS⟩ := MinimiserConstants.exists_isStayMove_isUncut hr hG L hL28 hLo
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨γ₀, hγ₀, fun F hγr haw hc0 hc1 hc2 hc3 hc48 hβ hβ1 => ?_⟩
  obtain ⟨mw₁, HB⟩ := HB F haw hc0 hc1 hc2 hc3
  refine ⟨max mw₁ (max (m₁ + 4) (m₂ + 4)), fun mw hmw₁ CD K hK => ?_⟩
  obtain ⟨M₁, HB⟩ := HB mw ((le_max_left _ _).trans hmw₁)
  obtain ⟨eMc₀, HS⟩ := HS K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, hc₀, hC₀, HS⟩ := HS eMc heMc
  have hI := F.δI_pos
  obtain ⟨Gf, hGf⟩ : ∃ Gf, Gf = F.gapFactor N R₀ CD := ⟨_, rfl⟩
  have hGf₀ : 0 ≤ Gf := hGf ▸ F.gapFactor_nonneg N R₀ CD
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 8 * (F.RW + 10) * (L : ℝ) ^ (mw + 1) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ := exists_long_small (Gf := Gf) (d := d) hI (show 0 < γ₀ / 4 by linarith only [hγ₀]) (show 2 ≤ L by omega)
  obtain ⟨e₃, he₃⟩ := Filter.eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < L by exact_mod_cast (by omega : 1 < L))).eventually_ge_atTop M₁)
  refine ⟨max e₁ (max e₂ (max e₃ (eMc + 5))), fun e hee γ hγ => ?_⟩
  obtain ⟨hee₁, hee₂, hee₃, hee₄⟩ : e₁ ≤ e ∧ e₂ ≤ e ∧ e₃ ≤ e ∧ eMc + 5 ≤ e := by simpa only [max_le_iff] using hee
  obtain ⟨c₂, C₁, hc₂, hC₁, HT⟩ := HT e hee₁
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (F.cGam' / (8 * (L : ℝ) ^ 4)) (γ / (64 * (L : ℝ) ^ 6 * (1 + 2560 * N)))) := ⟨_, rfl⟩
  have hcp : 0 < c := by rw [hc]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- the conditions on `α`
  obtain ⟨a1, ha1, h1⟩ := exists_mul_le (((2 * F.RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m₂) * (L : ℝ) ^ 3) hc5
  obtain ⟨a2, ha2, h2⟩ := exists_mul_le (2 * (L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * L * (L : ℝ) ^ mw + 2 * (L : ℝ) ^ m₂) * (L : ℝ) ^ 3) (half_pos hc0)
  obtain ⟨a3, ha3, h3⟩ := exists_mul_le (64 * (L : ℝ) ^ 6) hγ
  obtain ⟨a4, ha4, h4⟩ := exists_mul_le C₀ (half_pos hcp)
  obtain ⟨a5, ha5, h5⟩ := exists_mul_le C₁ (half_pos hcp)
  obtain ⟨a6, ha6, h6⟩ := exists_mul_le (Gf * (2 * C₁ / c + (2 * C₀ / c + 4 * C₀))) (show 0 < γ₀ / 4 by linarith only [hγ₀])
  refine ⟨min c₀ (min c₂ (min (1 / (48 * Real.sqrt N)) (min a1 (min a2 (min a3 (min a4 (min a5 a6))))))), by
    refine lt_min hc₀ (lt_min hc₂ (lt_min (by positivity) (lt_min ha1 (lt_min ha2 (lt_min ha3 (lt_min ha4 (lt_min ha5 ha6))))))), ?_⟩
  intro S hSL he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hR27 n hn hΩ hmT hmw hC ΩD _ A r' hr' hlog hrM' hg V α hα hαc Sb hSb κc comp Yc X Z hZ hreg hax hsupp hnear
  obtain ⟨hα₀, hα₂, hα₃, hα1, hα2, hα3, hα4, hα5, hα6⟩ : α ≤ c₀ ∧ α ≤ c₂ ∧ α ≤ 1 / (48 * Real.sqrt N) ∧ α ≤ a1 ∧ α ≤ a2 ∧ α ≤ a3 ∧ α ≤ a4 ∧ α ≤ a5 ∧ α ≤ a6 := by simpa only [le_min_iff] using hαc
  replace h1 := h1 α hα hα1
  replace h2 := h2 α hα hα2
  replace h3 := h3 α hα hα3
  replace h4 := h4 α hα hα4
  replace h5 := h5 α hα hα5
  replace h6 := h6 α hα hα6
  subst hSL
  have h126 (m : ℕ) (hm : m + 4 ≤ mw) : 6 * S.L * (21 * S.L) * S.L ^ m ≤ S.L ^ mw := by
    refine le_trans ?_ (Nat.pow_le_pow_right S.L_pos hm)
    have h7 : 126 ≤ S.L * S.L := le_trans (by norm_num) (Nat.mul_le_mul hL28 hL28)
    calc _ = 126 * (S.L * S.L * S.L ^ m) := by ring
      _ ≤ S.L * S.L * (S.L * S.L * S.L ^ m) := Nat.mul_le_mul_right _ h7
      _ = _ := by ring
  have hΩ' : D.toSeqDom.Ω (n + 2) = ∅ := by
    show S.toTorus (D.Ω (n + 2)) = ∅
    rw [hΩ, Scales.toTorus_empty]
  obtain ⟨HBg, hco⟩ := HB γ hγ D.toSeqDom n hR₀.symm hn hmT hR27 hΩ' (he₃ e hee₃) hmw hC CD A hr' hlog hrM'
  -- the moves from `V` to the configurations of the walks
  obtain ⟨hstay, huncut⟩ := HS rfl D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ hn hΩ hee₄ hmT A (h126 m₂ ((le_max_right _ _).trans ((le_max_right _ _).trans hmw₁))) hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg hα hα₀
    (by linarith only [h1]) (by linarith only [h2]) h3 hα₃ c hc (by linarith only [h4, hcp]) Sb (fun _ : Unit => Yc X)
    (fun ι _ hι => ⟨(hsupp ι hι).trans hZ, restrict_mem_regularFields_of_subset (hsupp ι hι) hreg, fun x hx => hax x (hsupp ι hι hx)⟩)
  have hdc (p x : Site S.size) : dinf (p.cast D.size_eq_N0 : Site (SequenceAverages.N0 (walkSeq D.toSeqDom n mw hmw hC))) (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 (walkSeq D.toSeqDom n mw hmw hC))) = dinf p x := dinf_cast D.size_eq_N0 p x
  refine ⟨fun ι hι => (huncut _ ι () rfl hι).1, fun {f} hf hfX hfo => ?_⟩
  -- the side of the cubes
  obtain ⟨T, hT⟩ : ∃ T, T = S.L ^ (e + n) := ⟨_, rfl⟩
  have hTp : 0 < T := hT ▸ pow_pos S.L_pos _
  have hT' : T = S.L ^ e * S.L ^ n := by rw [hT, pow_add]
  have hsize : 12 * T ≤ S.size := by
    have h7 : 10 * S.L ^ e < S.L ^ S.mT := hmT
    have h8 : S.L ^ (n + 1) ≤ S.L ^ S.k := Nat.pow_le_pow_right S.L_pos hn
    calc 12 * T ≤ 10 * S.L ^ e * (S.L * S.L ^ n) := by
          rw [hT']
          calc _ = 12 * 1 * (S.L ^ e * S.L ^ n) := by ring
            _ ≤ 10 * S.L * (S.L ^ e * S.L ^ n) := Nat.mul_le_mul_right _ (by omega)
            _ = _ := by ring
      _ ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul h7.le (by rw [← pow_succ']; exact h8)
      _ ≤ S.size := by rw [← pow_add, Scales.size]; omega
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 / (c / (C₁ * α)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) := ⟨_, rfl⟩
  have hε₀ : 0 ≤ ε := by rw [hε]; positivity
  have key := A.weightForm_lower_of_cubes (comp := comp) (Yc := Yc) (HBg Sb hSb) (HBg _ subset_rfl) hγr hSb hcx hε₀ hγ₀.le hco (ℓ₀ := (S.L : ℝ) ^ e) le_rfl
    (Ψ := fun ι => (⟨D.walkField P hn hg V (A.outerω Sb ι).X, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (D.walkField P hn hg V (A.outerω Sb ι).X)⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N)) (X := X)
    (fun ι hι => (huncut _ ι () rfl hι).1) hf hfX hfo (T := T) (m := n) hTp (le_trans (by omega) (hsize.trans_eq D.size_eq_N0)) (oldSeq_Ω_gt D.toSeqDom (Nat.lt_succ_self n)) fun s' ⟨c', hfc', hcs'⟩ => by
      obtain ⟨s, rfl⟩ := Site.cast_surjective D.size_eq_N0 s'
      obtain ⟨p', hp'⟩ := Site.cast_surjective D.size_eq_N0 (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c')
      have hcX : comp c' = X := by_contra fun h => hfc' (hfX _ h)
      have hcO : c' ∈ A.outerSet Sb := by_contra fun h => hfc' (hfo _ h)
      obtain ⟨hn1, hn2⟩ := hnear c' hcX hcO
      rw [← hp'] at hcs' hn1 hn2
      rw [← hT] at hn1 hn2
      have hps := mem_box_cast D.size_eq_N0 T p' s hcs'
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Site S.size, x₀ = fun μ ↦ s μ - ((5 * T : ℕ) : ZMod S.size) := ⟨_, rfl⟩
      have hpB : p' ∈ Cubes.box x₀ fun _ ↦ 11 * T := hx₀ ▸ Cubes.mem_box_of_dinf_le hps (by rw [dinf_self]; omega)
      obtain ⟨u, hu, hmove⟩ := HT rfl D hR27 hn hΩ hmT A (h126 m₁ ((le_max_left _ _).trans ((le_max_right _ _).trans hmw₁))) hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 hg hα hα₂ c hc (by linarith only [h5, hcp])
        (x₀ := x₀) (q := 11 * T) (by omega) (by rw [← hT']; omega) (by have h7 : S.L ^ n ≤ T := by { rw [hT']; exact Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _) }; omega) hZ
        (fun y hy z hz => by
          have h7 := Cubes.dinf_le_of_mem_box hpB hy
          have h8 := dinf_triangle p' y z
          have h9 : 40 * T < dinf p' z := lt_of_not_ge fun h => hz (hn1 z ((hdc p' z).trans_le h))
          rw [← hT']
          omega) hreg
      refine ⟨u, {x' | ∀ x : Site S.size, x.cast D.size_eq_N0 = x' → ∀ z ∉ Cubes.box x₀ fun _ ↦ 11 * T, 3 * T ≤ dinf x z}, hu, fun x' hx' => ?_, fun ι hι => ?_, fun c'' hf'' hs'' x' hx' => ?_⟩
      · by_contra hxY
        obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
        have h7 := hn2 _ hxY
        replace h7 := h7.trans_eq (hdc p' x)
        have h8 : x ∈ Cubes.box x₀ fun _ ↦ 11 * T := by
          by_contra h9
          have h10 := hx' x rfl x h9
          rw [dinf_self] at h10
          omega
        have h9 := Cubes.dinf_le_of_mem_box hpB h8
        omega
      · have hιY : (A.outerω Sb ι).X ⊆ Yc X := fun x' hx' => by
          by_contra hxY
          obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
          have h7 := hn2 _ hxY
          replace h7 := h7.trans_eq (hdc p' x)
          have h8 : x ∈ Cubes.box x₀ fun _ ↦ 11 * T := by
            by_contra h9
            have h10 := hι hx' x rfl x h9
            rw [dinf_self] at h10
            omega
          have h9 := Cubes.dinf_le_of_mem_box hpB h8
          omega
        have h7 := hmove (A.outerω Sb ι).X fun x hx z hz => by rw [← hT]; exact hι hx x rfl z hz
        have h6 : WalkMove A.hD F.RW hG (F.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X
            (⟨V.toConfig.cast D.size_eq_N0, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (V.toConfig.cast D.size_eq_N0)⟩ : Quad (walkSeq D.toSeqDom n mw hmw hC) N)
            ⟨D.walkField P hn hg V (A.outerω Sb ι).X, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (D.walkField P hn hg V (A.outerω Sb ι).X)⟩ (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) := hstay ι () hιY
        have h8 := WalkMove.gauge_covariant (S := walkSeq D.toSeqDom n mw hmw hC) hcx hu (fun Φ hΦ => admissible_QGamXT_gauge hG hcx hu hΦ) h6
        rw [hε]
        exact h7.trans h8
      · obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
        obtain ⟨p, hp⟩ := Site.cast_surjective D.size_eq_N0 (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c'')
        rw [← hp] at hs''
        have hps' := mem_box_cast D.size_eq_N0 T p s hs''
        have h7 : ∃ z ∉ Cubes.box x₀ fun _ ↦ 11 * T, dinf x z < 3 * T := by
          by_contra h7
          push Not at h7
          exact hx' fun y hy z hz => by rw [Site.cast_injective D.size_eq_N0 hy]; exact h7 z hz
        obtain ⟨z, hz, hxz⟩ := h7
        have h8 : 5 * T < dinf p z := lt_of_not_ge fun h => hz (hx₀ ▸ Cubes.mem_box_of_dinf_le hps' h)
        have h9 := dinf_triangle p x z
        have h10 : T < dinf p x := by omega
        have h11 := SeqDom.dF_ge_dinf (S := walkSeq D.toSeqDom n mw hmw hC) (m := n) (oldSeq_Ω_gt D.toSeqDom (Nat.lt_succ_self n)) (cm c'') (x.cast D.size_eq_N0)
        refine lt_of_lt_of_le ((lt_div_iff₀ (pow_pos (by exact_mod_cast S.L_pos) n)).2 ?_) h11
        have h13 := (congrArg (fun y => dinf y (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 (walkSeq D.toSeqDom n mw hmw hC)))) hp.symm).trans (hdc p x)
        have h12 : ((S.L ^ e * S.L ^ n : ℕ) : ℝ) < (dinf p x : ℝ) := by exact_mod_cast hT' ▸ h10
        push_cast at h12
        exact h12.trans_eq (congrArg (Nat.cast (R := ℝ)) h13.symm)
  -- the numbers
  obtain ⟨H, hH⟩ : ∃ H, H = ∑ c, hs2 (f c) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ c, ‖f c‖ ^ 2 := ⟨_, rfl⟩
  have hQH : Q ≤ N * H := by rw [hQ, hH, mul_sum]; exact sum_le_sum fun c _ => norm_sq_le_hs2 _
  have hQ₀ : 0 ≤ Q := hQ ▸ sum_nonneg fun c _ => by positivity
  have hH₀ : 0 ≤ H := hH ▸ sum_nonneg fun c _ => hs2_nonneg _
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = countND F.RW * F.outerC R₀ CD * (8 * R₀.toContSeq.c1 (1 / 2) (F.δI / 8)) := ⟨_, rfl⟩
  have hK₁' : N * K₁ ≤ Gf := by rw [hGf, hK₁]; exact le_max_right _ _
  have e1 : (walkSeq D.toSeqDom n mw hmw hC).toContSeq.c1 (1 / 2) (F.δI / 8) = R₀.toContSeq.c1 (1 / 2) (F.δI / 8) := by
    show 2 ^ 21 * (S.L : ℝ) ^ 8 * _ * _ = 2 ^ 21 * (R₀.L : ℝ) ^ 8 * _ * _
    rw [hR₀]
  have e2 : F.outerC (walkSeq D.toSeqDom n mw hmw hC) CD = F.outerC R₀ CD := ActNums.outerC_congr (F := F) hR₀.symm CD
  have e3 : diamC (walkSeq D.toSeqDom n mw hmw hC) F.RW = d := hd.symm
  have hLe : (0 : ℝ) < (S.L : ℝ) ^ e := pow_pos hL₀ _
  have e4 : 32 * ((walkSeq D.toSeqDom n mw hmw hC).L : ℝ) ^ n / (F.δI * T) = 32 / (F.δI * (S.L : ℝ) ^ e) := by
    show 32 * (S.L : ℝ) ^ n / (F.δI * T) = _
    have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos hL₀ _
    rw [hT']
    push_cast
    field_simp
  rw [e1, e2, e3, e4, ← hH, ← hQ] at key
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * Real.exp (-(F.δI / 8 * ((S.L : ℝ) ^ e - 2 * d))) + ε + 32 / (F.δI * (S.L : ℝ) ^ e) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; positivity
  have hGE : Gf * E ≤ γ₀ / 2 := by
    have h7 := he₂ e hee₂
    have h8 : ε = (2 * C₁ / c + (2 * C₀ / c + 4 * C₀)) * α := by rw [hε]; field_simp
    have h9 : Gf * E = Gf * (2 * Real.exp (-(F.δI / 8 * ((S.L : ℝ) ^ e - 2 * d))) + 32 / (F.δI * (S.L : ℝ) ^ e)) + Gf * (2 * C₁ / c + (2 * C₀ / c + 4 * C₀)) * α := by rw [hE, h8]; ring
    linarith only [h7, h6, h9]
  have h7 : E * K₁ * Q ≤ γ₀ / 2 * H := by
    have h8 : K₁ ≤ Gf / N := by rwa [le_div_iff₀ hN₀, mul_comm]
    calc E * K₁ * Q ≤ E * (Gf / N) * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hE₀) hQ₀
      _ ≤ E * (Gf / N) * (N * H) := mul_le_mul_of_nonneg_left hQH (by positivity)
      _ = Gf * E * H := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hGE hH₀
  have h8 : (2 * Real.exp (-(F.δI / 8 * ((S.L : ℝ) ^ e - 2 * d))) + ε) * (countND F.RW * F.outerC R₀ CD) * (8 * R₀.toContSeq.c1 (1 / 2) (F.δI / 8)) +
      countND F.RW * F.outerC R₀ CD * (32 / (F.δI * (S.L : ℝ) ^ e)) * (8 * R₀.toContSeq.c1 (1 / 2) (F.δI / 8)) = E * K₁ := by rw [hE, hK₁]; ring
  rw [h8] at key
  rw [← hH]
  linarith only [key, h7]

end CoreLean.WilsonLoop

end
