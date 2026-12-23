import OrderedBlockExistence

namespace BlockCycles

open scoped BigOperators

variable {α : Type*}

private theorem weighted_mean (a : α → ℝ) (u : List α) (hu : u ≠ []) :
    (u.map a).sum = (u.length : ℝ)*mean a u := by
  unfold mean
  have h : (u.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hu).ne'
  field_simp

private theorem mean_append_compare (a : α → ℝ) (u v : List α) (hu : u ≠ []) (hv : v ≠ []) :
    mean a u < mean a (u++v) ↔ mean a u < mean a v := by
  have hlen : (0:ℝ) < v.length := by exact_mod_cast List.length_pos_of_ne_nil hv
  have hlen' : (0:ℝ) < u.length := by exact_mod_cast List.length_pos_of_ne_nil hu
  have heq : (u.length:ℝ)*mean a u + (v.length:ℝ)*mean a v =
      ((u.length:ℝ)+(v.length:ℝ))*mean a (u++v) := by
    rw [← weighted_mean a u hu, ← weighted_mean a v hv, ← List.sum_append, ← List.map_append,
      weighted_mean a (u++v) (by simp [hu]), List.length_append, Nat.cast_add]
  constructor <;> intro h
  · by_contra! h'
    have hp := mul_le_mul_of_nonneg_left h' hlen.le
    have hq := mul_lt_mul_of_pos_left h (by positivity : 0 < (u.length:ℝ)+(v.length:ℝ))
    nlinarith [heq]
  · by_contra! h'
    have hp := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (u.length:ℝ)+(v.length:ℝ))
    have hq := mul_lt_mul_of_pos_left h hlen
    nlinarith [heq]

private theorem mean_append_ne (a : α → ℝ) (u v : List α) (hu : u ≠ []) (hv : v ≠ [])
    (h : mean a u ≠ mean a v) : mean a u ≠ mean a (u++v) := by
  intro he
  have hlen : (0:ℝ) < v.length := by exact_mod_cast List.length_pos_of_ne_nil hv
  have heq : (u.length:ℝ)*mean a u + (v.length:ℝ)*mean a v =
      ((u.length:ℝ)+(v.length:ℝ))*mean a (u++v) := by
    rw [← weighted_mean a u hu, ← weighted_mean a v hv, ← List.sum_append, ← List.map_append,
      weighted_mean a (u++v) (by simp [hu]), List.length_append, Nat.cast_add]
  apply h
  rw [← he] at heq
  have hn : ((v.length:ℝ)) ≠ 0 := hlen.ne'
  apply mul_left_cancel₀ hn
  nlinarith [heq]

/-- All distinct nonempty prefixes of a nodup word have different means under
generic label weights. -/
theorem prefix_means_ne (a : α → ℝ) (hg : GenericMeans a) (l : List α) (hn : l.Nodup)
    {i j : ℕ} (hi : 0 < i) (hj : j ≤ l.length) (hij : i < j) :
    mean a (l.take i) ≠ mean a (l.take j) := by
  let u := l.take i
  let v := (l.take j).drop i
  have he : u++v = l.take j := by
    dsimp [u,v]
    have hh := List.take_append_drop i (l.take j)
    rwa [List.take_take,min_eq_left hij.le] at hh
  have hu : u ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    change (l.take i).length = 0 at hlen
    rw [List.length_take,min_eq_left (by omega)] at hlen
    omega
  have hv : v ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    change ((l.take j).drop i).length = 0 at hlen
    rw [List.length_drop,List.length_take,min_eq_left hj] at hlen
    omega
  have hnodup : (u++v).Nodup := by
    rw [he]
    exact hn.sublist (List.take_sublist j l)
  obtain ⟨hu',hv',hd⟩ := List.nodup_append.mp hnodup
  rw [← he]
  exact mean_append_ne a u v hu hv (hg u v hu' hv' hu hv (fun x hx hy => hd x hx x hy rfl))

/-- Canonical ordered blocks, without requiring their union to be every label. -/
def OrderedCore (a : α → ℝ) (bs : List (List α)) : Prop :=
  (∀ b ∈ bs, b ≠ [] ∧ Canonical a b) ∧ bs.Pairwise (fun b c => mean a b < mean a c)

private theorem canonical_mean_lt (a : α → ℝ) (l : List α) (h : Canonical a l)
    {k : ℕ} (hk : 0 < k) (hkn : k < l.length) :
    mean a l < mean a (l.take k) := by
  have hlen : (l.take k).length = k := by rw [List.length_take,min_eq_left hkn.le]
  have hpos : (0:ℝ)<k := by exact_mod_cast hk
  unfold mean at ⊢
  rw [hlen,lt_div_iff₀ hpos,mul_comm]
  exact h k hk hkn

/-- In a canonical increasing-mean block list, the first block endpoint uniquely
minimizes the mean of every nonempty prefix of the flattened word. -/
theorem first_block_minimum (a : α → ℝ) (b : List α) (bs : List (List α))
    (h : OrderedCore a (b::bs)) {k : ℕ} (hk : 0 < k) (hkn : k ≤ (b::bs).flatten.length)
    (hne : k ≠ b.length) : mean a b < mean a ((b::bs).flatten.take k) := by
  have hb := h.1 b (by simp)
  by_cases hlt : k < b.length
  · change mean a b < mean a ((b++bs.flatten).take k)
    rw [List.take_append_of_le_length hlt.le]
    exact canonical_mean_lt a b hb.2 hk hlt
  · have hgt : b.length < k := by omega
    change mean a b < mean a ((b++bs.flatten).take k)
    rw [List.take_append, List.take_of_length_le hgt.le]
    have hn : k-b.length ≤ bs.flatten.length := by
      change k ≤ (b++bs.flatten).length at hkn
      rw [List.length_append] at hkn
      omega
    have hd : 0 < k-b.length := by omega
    have htail : OrderedCore a bs := ⟨fun l hl => h.1 l (List.mem_cons_of_mem _ hl), (List.pairwise_cons.mp h.2).2⟩
    cases bs with
    | nil => simp at hn; omega
    | cons c cs =>
      have hbc := (List.pairwise_cons.mp h.2).1 c (by simp)
      have hmin : mean a c ≤ mean a (((c::cs).flatten).take (k-b.length)) := by
        by_cases he : k-b.length = c.length
        · rw [he,List.flatten_cons,List.take_left]
        · exact (first_block_minimum a c cs htail hd hn he).le
      apply (mean_append_compare a b _ hb.1 ?_).mpr (hbc.trans_le hmin)
      intro hh
      have hh' := congrArg List.length hh
      rw [List.length_take,min_eq_left hn] at hh'
      simp at hh'
      omega
termination_by bs.length

/-- The mean comparisons recursively determine all block boundaries. -/
theorem orderedCore_flatten_injective (a : α → ℝ) (bs cs : List (List α))
    (hb : OrderedCore a bs) (hc : OrderedCore a cs) (hf : bs.flatten = cs.flatten) :
    bs = cs := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      exact ((hc.1 c (by simp)).1 ((List.flatten_eq_nil_iff.mp hf.symm) c (by simp))).elim
  | cons b bs ih =>
    cases cs with
    | nil =>
      exact ((hb.1 b (by simp)).1 ((List.flatten_eq_nil_iff.mp hf) b (by simp))).elim
    | cons c cs =>
      have hbpos := List.length_pos_of_ne_nil (hb.1 b (by simp)).1
      have hcpos := List.length_pos_of_ne_nil (hc.1 c (by simp)).1
      have hbl : b.length ≤ (c::cs).flatten.length := by
        rw [← hf,List.flatten_cons,List.length_append]
        omega
      have hcl : c.length ≤ (b::bs).flatten.length := by
        rw [hf,List.flatten_cons,List.length_append]
        omega
      have het : b.length = c.length := by
        by_contra hn
        have h1 := first_block_minimum a b bs hb hcpos hcl (Ne.symm hn)
        have h2 := first_block_minimum a c cs hc hbpos hbl hn
        rw [hf,List.flatten_cons,List.take_left] at h1
        rw [← hf,List.flatten_cons,List.take_left] at h2
        exact (lt_asymm h1 h2).elim
      have he : b = c := by
        have hh := congrArg (List.take b.length) hf
        change (b++bs.flatten).take b.length = (c++cs.flatten).take b.length at hh
        rwa [List.take_left,het,List.take_left] at hh
      subst c
      have htail : bs.flatten = cs.flatten := by
        have hh := congrArg (List.drop b.length) hf
        simpa only [List.flatten_cons,List.drop_left] using hh
      exact congrArg (List.cons b) (ih cs
        ⟨fun l hl => hb.1 l (List.mem_cons_of_mem _ hl),(List.pairwise_cons.mp hb.2).2⟩
        ⟨fun l hl => hc.1 l (List.mem_cons_of_mem _ hl),(List.pairwise_cons.mp hc.2).2⟩ htail)

/-- Greedily split any nodup word into canonical blocks ordered by increasing mean. -/
theorem exists_orderedCore (a : α → ℝ) (hg : GenericMeans a)
    (l : List α) (hn : l.Nodup) : ∃ bs, OrderedCore a bs ∧ bs.flatten = l := by
  classical
  by_cases hl : l = []
  · exact ⟨[], by simp [OrderedCore],hl.symm⟩
  have hlen := List.length_pos_of_ne_nil hl
  let f : ℕ → ℝ := fun k => mean a (l.take k)
  obtain ⟨k,hk,hmin'⟩ := Finset.exists_min_image (Finset.Icc 1 l.length) f
    ⟨l.length,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨hk1,hkl⟩ := Finset.mem_Icc.mp hk
  have hk0 : 0 < k := by omega
  have hmin (j : ℕ) (hj : 0 < j) (hjl : j ≤ l.length) (hjk : j ≠ k) : f k < f j := by
    apply lt_of_le_of_ne (hmin' j (Finset.mem_Icc.mpr ⟨by omega,hjl⟩))
    rcases lt_or_gt_of_ne hjk with h | h
    · exact (prefix_means_ne a hg l hn hj hkl h).symm
    · exact prefix_means_ne a hg l hn hk0 hjl h
  let b := l.take k
  let v := l.drop k
  have hb : b ≠ [] := by simp [b,List.take_eq_nil_iff,hk0.ne',hl]
  have hb_len : b.length = k := by simp [b,List.length_take,hkl]
  have hcanonical : Canonical a b := by
    intro j hj hjb
    rw [hb_len] at hjb
    have he := hmin j hj (by omega) (by omega)
    change mean a b < mean a (l.take j) at he
    change mean a b < ((l.take j).map a).sum / ((l.take j).length : ℝ) at he
    rw [List.length_take,min_eq_left (by omega : j ≤ l.length),
      lt_div_iff₀ (by exact_mod_cast hj : (0:ℝ)<j),mul_comm] at he
    simpa only [b,List.take_take,min_eq_left hjb.le] using he
  have hvnd : v.Nodup := hn.sublist (List.drop_sublist k l)
  obtain ⟨bs,hbs,hflat⟩ := exists_orderedCore a hg v hvnd
  refine ⟨b::bs,⟨?_,?_⟩,?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨hb,hcanonical⟩
    · exact hbs.1 d hd
  · apply List.pairwise_cons.mpr
    refine ⟨?_,hbs.2⟩
    intro d hd
    cases bs with
    | nil => simp at hd
    | cons c cs =>
      have hc := (hbs.1 c (by simp)).1
      have hcl := List.length_pos_of_ne_nil hc
      have he : l = b ++ c ++ cs.flatten := by
        change c ++ cs.flatten = v at hflat
        rw [List.append_assoc,hflat,List.take_append_drop]
      have hbc : mean a b < mean a c := by
        apply (mean_append_compare a b c hb hc).mp
        have hlen' : k+c.length ≤ l.length := by
          rw [he, List.length_append,List.length_append,hb_len]
          omega
        have hprefix : l.take (k+c.length) = b++c := by
          rw [he,← hb_len,← (show (b++c).length = b.length+c.length from List.length_append),List.take_left]
        have hh := hmin (k+c.length) (by omega) hlen' (by omega)
        change mean a b < mean a (l.take (k+c.length)) at hh
        rwa [hprefix] at hh
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hbc
      · exact hbc.trans ((List.pairwise_cons.mp hbs.2).1 d hd)
  · change b ++ bs.flatten = l
    rw [hflat,List.take_append_drop]
termination_by l.length
decreasing_by simp [List.length_drop]; omega

end BlockCycles
