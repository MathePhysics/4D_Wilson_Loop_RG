module

public import CoreLean.GridBox
public import CoreLean.GridQStar
public import CoreLean.GridHess

@[expose] public section

/-! # The one-cube terms of `lem:vertex-walks` under grid maps: agreement near a cube

At a cube with `CubeOK` and quadruples `Φ`, `Φ'` related by the grid map on `□̃⁹` (`Φ' = τΦ` there), the quadruples,
the functions `h_□`, `h_{τ□}` and a function and its transport on `X` agree on the boxes of the radius `5` around every
site `z` within `P + 5` of the centre of the cube and its image `τ(z)`, `P = L^{m_w+n}` (`quad_box`, `hW_box`,
`tr_box`). A function on `T` carried by the sites within `s ≤ 2P` of the centre and a function on `T'` carried by the
images of these sites, which agree at the matching sites, are related by the transport on `X` (`pt_transport`).
* `WGrid.P12`, `WGrid.lev_eq`, `WGrid.near_of_h`, `WGrid.img_of_h'`, `WGrid.quad_box`, `WGrid.hW_box`,
  `WGrid.tr_box`, `WGrid.pt_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge LatticePaths

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- `P_j = L^{m_w+j} ≥ 12`. -/
lemma P12 (j : ℕ) : (12 : ℤ) ≤ ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by
  have h : 12 ≤ G.S.L ^ G.mw := G.hM
  have h2 : G.S.L ^ G.mw ≤ G.S.L ^ (G.mw + j) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  exact_mod_cast h.trans h2

lemma N40 {j : ℕ} (hj : j ≤ G.n) : 40 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
  have := G.hsm40
  have hP : G.S.L ^ (G.mw + j) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have h : 40 * G.S.L ^ (G.mw + j) < SequenceAverages.N0 G.T := by
    show 40 * G.S.L ^ (G.mw + j) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
  exact_mod_cast h

lemma N40' {j : ℕ} (hj : j ≤ G.n) : 40 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have := G.hsm40'
  have hP : G.S.L ^ (G.mw + j) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have h : 40 * G.S.L ^ (G.mw + j) < SequenceAverages.N0 G.T' := by
    show 40 * G.S.L ^ (G.mw + j) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
  exact_mod_cast h

lemma N3 : 3 ≤ SequenceAverages.N0 G.T := by
  have h1 := G.P12 0
  have h2 := G.N40 (Nat.zero_le _)
  have : (3 : ℤ) ≤ (SequenceAverages.N0 G.T : ℤ) := by omega
  exact_mod_cast this

lemma N3' : 3 ≤ SequenceAverages.N0 G.T' := by
  have h1 := G.P12 0
  have h2 := G.N40' (Nat.zero_le _)
  have : (3 : ℤ) ≤ (SequenceAverages.N0 G.T' : ℤ) := by omega
  exact_mod_cast this

/-- The side `L^{m_M+j}` of a cube with `CubeOK` is `P`. -/
lemma lev_eq {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl

/-- **A site whose box of the radius `5` meets the support of `h_□` lies within `P + 5` of the centre.** -/
lemma near_of_h {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} {v : Fin 4 → ℤ}
    (hv : ∀ i, |v i| ≤ 5) (h : hWDir _ G.hM G.hR G.hD q (ofs z v) ≠ 0) :
    ∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5 := by
  have hP := G.P12 q.1
  have hN := G.N40 hq.2.2.1
  have h0 : ∀ i, |((ofs z v) i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    have := abs_vma_enl_zero q (hWDir_ne_enl G.hD q h) i
    rwa [G.lev_eq hq] at this
  have hv' : ∀ i, |(-v) i| ≤ 5 := fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i
  have := G.near_ofs q h0 hv' (by omega)
  rwa [ofs_ofs, add_neg_cancel, ofs_zero] at this

/-- **A site of `T'` whose box of the radius `5` meets the support of `h_{τ□}` is the image of a site within `P + 5`
of the centre.** -/
lemma img_of_h' {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {y : Site (SequenceAverages.N0 G.T')} {v : Fin 4 → ℤ}
    (hv : ∀ i, |v i| ≤ 5) (h : hWDir _ G.hM' G.hR' G.hD' (G.cm q) (ofs y v) ≠ 0) :
    ∃ z, (∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5) ∧ G.τ.map z = y := by
  have hP := G.P12 q.1
  have hN := G.N40 hq.2.2.1
  have hN' := G.N40' hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have h3 := G.hρB3 _ hq.2.2.1
  obtain ⟨x, hxX, hx⟩ := (G.hsuppX hq).2 _ h
  have hxh : hWDir _ G.hM G.hR G.hD q x ≠ 0 := by
    rw [← G.hmapH hq x hxX (Or.inr (by rw [hx]; exact h)), hx]
    exact h
  have h0 : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    have := abs_vma_enl_zero q (hWDir_ne_enl G.hD q hxh) i
    rwa [G.lev_eq hq] at this
  have hv' : ∀ i, |(-v) i| ≤ 5 := fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i
  have hzX := (G.box_gen hq h0 (r := 5) (by omega) ((-v) ∘ G.τ.σ) fun i => hv' _).1
  refine ⟨ofs x ((-v) ∘ G.τ.σ), G.near_ofs q h0 (fun i => hv' _) (by omega), ?_⟩
  rw [G.τ.map_ofs hxX hzX (fun i => by have := hv' (G.τ.σ i); rw [Function.comp_apply]; omega)
    (fun i => by have := hv' (G.τ.σ i); rw [Function.comp_apply]; omega), hx, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id, ofs_ofs, add_neg_cancel, ofs_zero]

/-- The sites within `P + 12` of the centre of a cube with `CubeOK` lie in `□̃⁹`. -/
lemma mem_enl9 {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {w : Site (SequenceAverages.N0 G.T)}
    (hw : ∀ i, |(w i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 12) : w ∈ enl q 9 := by
  have hP := G.P12 q.1
  rw [mem_enl_iff_vma]
  intro ν
  rw [G.lev_eq hq, show ((9 + 1 : ℕ) : ℤ) = 10 by norm_num]
  have := hw ν
  rw [abs_le] at this
  constructor <;> omega

/-- **The quadruples agree on the boxes of the radius `5`** around a site within `P + 5` of the centre of a good cube
with `CubeOK` and its image, when `Φ' = τΦ` on `τ(□̃⁹)`. -/
lemma quad_box {Φ : Quad G.T N} {Φ' : Quad G.T' N} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK Φ.U Φ'.U q)
    (hg : G.Good q) (hE : G.τ.QuadCorr (enl q 9) Φ Φ')
    {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5) :
    (∀ μ, BoxAgree G.τ.σ (Φ.U μ) (Φ'.U (G.τ.σ μ)) z (G.τ.map z) 5) ∧
      (∀ μ ν, BoxAgree G.τ.σ (Φ.K μ ν) (Φ'.K (G.τ.σ μ) (G.τ.σ ν)) z (G.τ.map z) 5) ∧
      BoxAgree G.τ.σ Φ.ψ Φ'.ψ z (G.τ.map z) 5 ∧ ∀ μ, BoxAgree G.τ.σ (Φ.p μ) (Φ'.p (G.τ.σ μ)) z (G.τ.map z) 5 := by
  have hP := G.P12 q.1
  have hN := G.N40 hq.2.2.1
  have hN' := G.N40' hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  -- the sites near the cube: in `□̃⁹`, in `X`, mapped by the translation
  have hnear : ∀ w : Site (SequenceAverages.N0 G.T),
      (∀ i, |(w i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 12) → w ∈ enl q 9 ∧ w ∈ G.X :=
    fun w hw => ⟨G.mem_enl9 hq hw, hg.2 (G.mem_enl9 hq hw)⟩
  have hzX := (hnear z fun i => by have := hz i; omega).2
  have hstep : ∀ (w : Site (SequenceAverages.N0 G.T)) (b : ℤ),
      (∀ i, |(w i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + b) → b ≤ 11 → ∀ μ,
      (∀ i, |((w + CoreLean.unit (SequenceAverages.N0 G.T) μ) i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + (b + 1)) := by
    intro w b hw hb μ
    rw [add_unit_eq_ofs]
    have := G.near_ofs q hw (v := Pi.single μ 1) (b := 1) (fun i => abs_single_le_one μ i (by norm_num)) (by omega)
    simpa [add_assoc] using this
  have hmapU : ∀ (w : Site (SequenceAverages.N0 G.T)) (μ : Fin 4), w ∈ G.X →
      w + CoreLean.unit (SequenceAverages.N0 G.T) μ ∈ G.X →
      G.τ.map (w + CoreLean.unit (SequenceAverages.N0 G.T) μ) = G.τ.map w + CoreLean.unit (SequenceAverages.N0 G.T') (G.τ.σ μ) := fun w μ h1 h2 => G.τ.map_add_unit G.N3 G.N3' μ h1 h2
  have hv : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((5 : ℕ) : ℤ)) →
      (∀ i, |((ofs z v) i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 10) ∧
        G.τ.map (ofs z v) = ofs (G.τ.map z) (v ∘ G.τ.σ.symm) := fun v hv' => by
    have hv5 : ∀ i, |v i| ≤ 5 := fun i => by exact_mod_cast hv' i
    have h1 := G.near_ofs q hz hv5 (by omega)
    refine ⟨fun i => by have := h1 i; omega, ?_⟩
    exact G.τ.map_ofs hzX (hnear _ fun i => by have := h1 i; omega).2 (fun i => by have := hv5 i; omega)
      (fun i => by have := hv5 i; omega)
  refine ⟨fun μ v hv5 => ?_, fun μ ν v hv5 => ?_, fun v hv5 => ?_, fun μ v hv5 => ?_⟩
  · obtain ⟨hw, hmap⟩ := hv v hv5
    obtain ⟨hw9, hwX⟩ := hnear (ofs z v) fun i => by have := hw i; omega
    have hwe := hstep _ 10 hw (by norm_num) μ
    obtain ⟨hwe9, hweX⟩ := hnear (ofs z v + CoreLean.unit (SequenceAverages.N0 G.T) μ) fun i => by
      have := hwe i; omega
    rw [← hmap, (hE.1.2.1 (G.τ.σ μ) _ ⟨_, hw9, rfl⟩ (by rw [← hmapU _ μ hwX hweX]; exact ⟨_, hwe9, rfl⟩)).1,
      (G.τ.transportQuad_map Φ hw9 hwX).1 μ]
  · obtain ⟨hw, hmap⟩ := hv v hv5
    obtain ⟨hw9, hwX⟩ := hnear (ofs z v) fun i => by have := hw i; omega
    have hwe := hstep _ 10 hw (by norm_num) μ
    obtain ⟨hwe9, hweX⟩ := hnear (ofs z v + CoreLean.unit (SequenceAverages.N0 G.T) μ) fun i => by
      have := hwe i; omega
    have hwf := hstep _ 10 hw (by norm_num) ν
    obtain ⟨hwf9, hwfX⟩ := hnear (ofs z v + CoreLean.unit (SequenceAverages.N0 G.T) ν) fun i => by
      have := hwf i; omega
    have hwef := hstep _ 11 hwe (by norm_num) ν
    obtain ⟨hwef9, hwefX⟩ := hnear (ofs z v + CoreLean.unit (SequenceAverages.N0 G.T) μ + CoreLean.unit (SequenceAverages.N0 G.T) ν) fun i => by
      have := hwef i; omega
    rw [← hmap, hE.1.2.2 (G.τ.σ μ) (G.τ.σ ν) _ ⟨_, hw9, rfl⟩ (by rw [← hmapU _ μ hwX hweX]; exact ⟨_, hwe9, rfl⟩)
      (by rw [← hmapU _ ν hwX hwfX]; exact ⟨_, hwf9, rfl⟩)
      (by rw [← hmapU _ μ hwX hweX, ← hmapU _ ν hweX hwefX]; exact ⟨_, hwef9, rfl⟩),
      (G.τ.transportQuad_map Φ hw9 hwX).2.1 μ ν]
  · obtain ⟨hw, hmap⟩ := hv v hv5
    obtain ⟨hw9, hwX⟩ := hnear (ofs z v) fun i => by have := hw i; omega
    rw [← hmap, hE.1.1 _ ⟨_, hw9, rfl⟩, (G.τ.transportQuad_map Φ hw9 hwX).2.2.1]
  · obtain ⟨hw, hmap⟩ := hv v hv5
    obtain ⟨hw9, hwX⟩ := hnear (ofs z v) fun i => by have := hw i; omega
    have hwe := hstep _ 10 hw (by norm_num) μ
    obtain ⟨hwe9, hweX⟩ := hnear (ofs z v + CoreLean.unit (SequenceAverages.N0 G.T) μ) fun i => by
      have := hwe i; omega
    rw [← hmap, (hE.1.2.1 (G.τ.σ μ) _ ⟨_, hw9, rfl⟩ (by rw [← hmapU _ μ hwX hweX]; exact ⟨_, hwe9, rfl⟩)).2,
      (G.τ.transportQuad_map Φ hw9 hwX).2.2.2 μ]

/-- **`h_□` and `h_{τ□}` agree on the boxes of the radius `5`** around a site within `P + 5` of the centre and its
image. -/
lemma hW_box {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5) :
    BoxAgree G.τ.σ (hWDir _ G.hM G.hR G.hD q) (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) z (G.τ.map z) 5 := by
  have hP := G.P12 q.1
  have hN := G.N40 hq.2.2.1
  have hN' := G.N40' hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have h3 := G.hρB3 _ hq.2.2.1
  intro v hv
  have hv5 : ∀ i, |v i| ≤ 5 := fun i => by exact_mod_cast hv i
  have hzX : z ∈ G.X := by
    have := (G.box_gen hq hz (r := 0) (by omega) 0 (fun i => by simp)).1
    rwa [ofs_zero] at this
  have hwX := (G.box_gen hq hz (r := 5) (by omega) v hv5).1
  rw [← G.τ.map_ofs hzX hwX (fun i => by have := hv5 i; omega) (fun i => by have := hv5 i; omega)]
  by_cases h : hWDir _ G.hM G.hR G.hD q (ofs z v) ≠ 0 ∨
      hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map (ofs z v)) ≠ 0
  · exact G.hmapH hq _ hwX h
  · push Not at h
    rw [h.1, h.2]

/-- **A function and its transport on `X` agree on the boxes of the radius `5`** around a site within `P + 5` of the
centre and its image. -/
lemma tr_box {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 5)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    BoxAgree G.τ.σ f (G.τ.transportL G.X f) z (G.τ.map z) 5 := by
  have hP := G.P12 q.1
  have hN := G.N40 hq.2.2.1
  have hN' := G.N40' hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have h3 := G.hρB3 _ hq.2.2.1
  intro v hv
  have hv5 : ∀ i, |v i| ≤ 5 := fun i => by exact_mod_cast hv i
  have hzX : z ∈ G.X := by
    have := (G.box_gen hq hz (r := 0) (by omega) 0 (fun i => by simp)).1
    rwa [ofs_zero] at this
  have hwX := (G.box_gen hq hz (r := 5) (by omega) v hv5).1
  rw [← G.τ.map_ofs hzX hwX (fun i => by have := hv5 i; omega) (fun i => by have := hv5 i; omega)]
  exact G.τ.transportL_map_mem _ hwX hwX

/-- **A pointwise identity near a cube is a transport identity**: `F' = T_X F` for functions `F` carried by the sites
within `s ≤ 2P` of the centre and `F'` carried by their images, which agree at the matching sites. -/
theorem pt_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {s : ℤ} (hs : s ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
    (F : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (F' : Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)
    (hF : ∀ z, F z ≠ 0 → ∀ i, |(z i - ciSite q i).valMinAbs| ≤ s)
    (hF' : ∀ y, F' y ≠ 0 → ∃ z, (∀ i, |(z i - ciSite q i).valMinAbs| ≤ s) ∧ G.τ.map z = y)
    (hpt : ∀ z, (∀ i, |(z i - ciSite q i).valMinAbs| ≤ s) → F' (G.τ.map z) = F z) :
    F' = G.τ.transportL G.X F := by
  funext y
  by_cases hy : ∃ z, (∀ i, |(z i - ciSite q i).valMinAbs| ≤ s) ∧ G.τ.map z = y
  · obtain ⟨z, hz, rfl⟩ := hy
    have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
    have hzX := G.near2_X hq fun i => (hz i).trans (by omega)
    rw [G.τ.transportL_map_mem _ hzX hzX]
    exact hpt z hz
  · have hL : F' y = 0 := by
      by_contra h
      exact hy (hF' y h)
    rw [hL]
    by_cases hx : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
    · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hx
      rw [G.τ.transportL_map_mem _ hxX hxX]
      by_contra h
      exact hy ⟨x, hF x (Ne.symm h), rfl⟩
    · rw [G.τ.transportL_nmem _ hx]

end WGrid

end GridMaps
end CoreLean
