import OMAStatements.S_oeis_a393317
import Mathlib


namespace V11SoundTest

open OMA.S_oeis_a393317

lemma runs_pos {rule : ℕ} {c : Config} {k : ℕ} {z : Option Config}
    (h : Runs rule c k z) : 1 ≤ k := by
  cases h <;> omega

lemma runs_of_step_none {rule : ℕ} {c : Config} {k : ℕ} {z : Option Config}
    (hs : step rule c = none) (hr : Runs rule c k z) : k = 1 ∧ z = none := by
  cases hr with
  | one => exact ⟨rfl, hs⟩
  | more h1 _ => rw [hs] at h1; cases h1

lemma runs_of_step_some {rule : ℕ} {c d : Config} {k : ℕ} {z : Option Config}
    (hs : step rule c = some d) (hr : Runs rule c k z) :
    (k = 1 ∧ z = some d) ∨ (∃ t, k = t + 1 ∧ Runs rule d t z) := by
  cases hr with
  | one => exact Or.inl ⟨rfl, hs⟩
  | more h1 h2 =>
    rw [hs] at h1; injection h1 with hd; subst hd
    exact Or.inr ⟨_, rfl, h2⟩

lemma runs_of_step_some_none {rule : ℕ} {c d : Config} {k : ℕ}
    (hs : step rule c = some d) (hr : Runs rule c k none) :
    ∃ t, k = t + 1 ∧ Runs rule d t none := by
  rcases runs_of_step_some hs hr with ⟨_, h⟩ | h
  · cases h
  · exact h

lemma runs_det_aux {rule : ℕ} {c : Config} {k₁ : ℕ} {z : Option Config}
    (h₁ : Runs rule c k₁ z) (hz : z = none) {k₂ : ℕ} (h₂ : Runs rule c k₂ none) :
    k₁ = k₂ := by
  induction h₁ generalizing k₂ with
  | one c => exact (runs_of_step_none hz h₂).1.symm
  | more hs _ ih =>
    obtain ⟨t₂, rfl, hr₂⟩ := runs_of_step_some_none hs h₂
    exact congrArg (· + 1) (ih hz hr₂)

lemma runs_det {rule : ℕ} {c : Config} {k₁ k₂ : ℕ}
    (h₁ : Runs rule c k₁ none) (h₂ : Runs rule c k₂ none) : k₁ = k₂ :=
  runs_det_aux h₁ rfl h₂

lemma runs_same_len_det {rule : ℕ} {c : Config} {k : ℕ} {z₁ z₂ : Option Config}
    (h₁ : Runs rule c k z₁) (h₂ : Runs rule c k z₂) : z₁ = z₂ := by
  induction h₁ generalizing z₂ with
  | one c =>
    cases h₂ with
    | one => rfl
    | more _ hr => have := runs_pos hr; omega
  | more hs hr₁ ih =>
    cases h₂ with
    | one => have := runs_pos hr₁; omega
    | more hs₂ hr₂ =>
      rw [hs] at hs₂; injection hs₂ with hd; subst hd
      exact ih hr₂

lemma runs_trans_aux {rule : ℕ} {c d : Config} {k₁ k₂ : ℕ} {z₁ z : Option Config}
    (h₁ : Runs rule c k₁ z₁) (hz : z₁ = some d) (h₂ : Runs rule d k₂ z) :
    Runs rule c (k₁ + k₂) z := by
  induction h₁ with
  | one c => simpa [Nat.add_comm 1 k₂] using Runs.more hz h₂
  | @more c' d' t' z' hs _ ih =>
    have hsub : Runs rule d' (t' + k₂) z := ih hz
    have heq : (t' + 1) + k₂ = (t' + k₂) + 1 := by omega
    rw [heq]; exact Runs.more hs hsub

lemma runs_trans {rule : ℕ} {c d : Config} {k₁ k₂ : ℕ} {z : Option Config}
    (h₁ : Runs rule c k₁ (some d)) (h₂ : Runs rule d k₂ z) :
    Runs rule c (k₁ + k₂) z :=
  runs_trans_aux h₁ rfl h₂

def SubRun (rule : ℕ) (s : Bool) (h : ℕ) (k : ℕ) (es : Bool) (eh : ℕ) : Prop :=
  ∀ L : List Bool, Runs rule ⟨s, L, h⟩ k (outward es eh L)

lemma subRun_pos {rule : ℕ} {s : Bool} {h k : ℕ} {es : Bool} {eh : ℕ}
    (hr : SubRun rule s h k es eh) : 1 ≤ k :=
  runs_pos (hr [])

lemma subRun_det {rule : ℕ} {s : Bool} {h k₁ k₂ : ℕ} {es₁ es₂ : Bool} {eh₁ eh₂ : ℕ}
    (h₁ : SubRun rule s h k₁ es₁ eh₁) (h₂ : SubRun rule s h k₂ es₂ eh₂) :
    k₁ = k₂ ∧ es₁ = es₂ ∧ eh₁ = eh₂ := by
  have hk : k₁ = k₂ := runs_det (h₁ []) (h₂ [])
  subst hk
  have hz := runs_same_len_det (h₁ [false]) (h₂ [false])
  simp only [outward, Bool.toNat_false, Nat.add_zero] at hz
  injection hz with hc
  injection hc with hs hh
  exact ⟨rfl, hs, by omega⟩

def decodeStepFast (rule : ℕ) (s : Bool) (bOdd : Bool) : Bool × Bool × Bool :=
  let shift := (if s then 0 else 6) + (if bOdd then 3 else 0)
  let d := Nat.land (Nat.shiftRight rule shift) 7
  (Nat.ble 4 d, Nat.ble 2 (Nat.land d 3), Nat.beq (Nat.land d 1) 1)

lemma shiftRight_eq_div (n k : ℕ) : Nat.shiftRight n k = n / 2 ^ k :=
  Nat.shiftRight_eq_div_pow n k

lemma shiftRight_1 (n : ℕ) : Nat.shiftRight n 1 = n / 2 := by
  rw [shiftRight_eq_div]; simp

lemma shiftRight_2 (n : ℕ) : Nat.shiftRight n 2 = n / 4 := by
  rw [shiftRight_eq_div]; norm_num

lemma shiftRight_3 (n : ℕ) : Nat.shiftRight n 3 = n / 8 := by
  rw [shiftRight_eq_div]; norm_num

lemma shiftLeft_1 (k : ℕ) : Nat.shiftLeft 1 k = 2 ^ k := by
  simp [Nat.shiftLeft_eq]

lemma land_eq_mod_8 (n : ℕ) : Nat.land n 7 = n % 8 := by
  change n &&& (2 ^ 3 - 1) = n % 2 ^ 3
  exact Nat.and_two_pow_sub_one_eq_mod n 3

lemma land_eq_mod_4 (n : ℕ) : Nat.land n 3 = n % 4 := by
  change n &&& (2 ^ 2 - 1) = n % 2 ^ 2
  exact Nat.and_two_pow_sub_one_eq_mod n 2

lemma land_eq_mod_2 (n : ℕ) : Nat.land n 1 = n % 2 := by
  change n &&& (2 ^ 1 - 1) = n % 2 ^ 1
  exact Nat.and_two_pow_sub_one_eq_mod n 1

lemma ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h]; exact Nat.ble_eq.mpr h
  · rw [decide_eq_false h]
    cases hb : Nat.ble a b
    · rfl
    · exfalso; exact h (Nat.ble_eq.mp hb)

lemma beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases hb : Nat.beq a b
    · rfl
    · exfalso; exact h (Nat.eq_of_beq_eq_true hb)

lemma testBit_zero_eq (h : ℕ) : Nat.testBit h 0 = decide (h % 2 = 1) := by
  simp [Nat.testBit_zero]

lemma step_eq_decodeFast (rule : ℕ) (s : Bool) (L : List Bool) (h : ℕ) :
    step rule ⟨s, L, h⟩ =
      let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit h 0)
      if isOut then outward ns (2 * (h / 2) + w.toNat) L
      else some ⟨ns, w :: L, h / 2⟩ := by
  dsimp only [step, decodeStepFast]
  rw [testBit_zero_eq]
  have hshift : (if s then 0 else 6) + (if decide (h % 2 = 1) then 3 else 0) =
      3 * ((if s then 0 else 2) + h % 2) := by
    have : h % 2 = 0 ∨ h % 2 = 1 := by omega
    rcases this with h0 | h1
    · cases s <;> simp [h0]
    · cases s <;> simp [h1]
  rw [hshift, shiftRight_eq_div, land_eq_mod_8, land_eq_mod_4, land_eq_mod_2]
  have hpow8 : (2 : ℕ) ^ (3 * ((if s then 0 else 2) + h % 2)) = 8 ^ ((if s then 0 else 2) + h % 2) := by
    rw [pow_mul]; norm_num
  rw [hpow8, ble_eq_decide, ble_eq_decide, beq_eq_decide]
  by_cases hd : (rule / 8 ^ ((if s then 0 else 2) + h % 2) % 8) % 2 = 1
  · simp [hd]
  · simp [-Bool.not_eq_true]

lemma subRun_outF {rule : ℕ} {s : Bool} {h : ℕ} {ns w : Bool}
    (hd : decodeStepFast rule s (Nat.testBit h 0) = (ns, w, true)) :
    SubRun rule s h 1 ns (2 * (h / 2) + w.toNat) := by
  intro L
  have hs : step rule ⟨s, L, h⟩ = outward ns (2 * (h / 2) + w.toNat) L := by
    rw [step_eq_decodeFast, hd]; rfl
  rw [← hs]; exact Runs.one _

lemma subRun_inF {rule : ℕ} {s : Bool} {h : ℕ} {ns w : Bool}
    {k₁ k₂ : ℕ} {es₁ es : Bool} {eh₁ eh : ℕ}
    (hd : decodeStepFast rule s (Nat.testBit h 0) = (ns, w, false))
    (h₁ : SubRun rule ns (h / 2) k₁ es₁ eh₁)
    (h₂ : SubRun rule es₁ (2 * eh₁ + w.toNat) k₂ es eh) :
    SubRun rule s h (1 + k₁ + k₂) es eh := by
  intro L
  have hs : step rule ⟨s, L, h⟩ = some ⟨ns, w :: L, h / 2⟩ := by
    rw [step_eq_decodeFast, hd]; rfl
  have h12 := runs_trans (h₁ (w :: L)) (h₂ L)
  have heq : 1 + k₁ + k₂ = (k₁ + k₂) + 1 := by omega
  rw [heq]; exact Runs.more hs h12

lemma runs_none_decomp :
    ∀ k : ℕ, ∀ {rule : ℕ} {s : Bool} {L : List Bool} {h : ℕ},
      Runs rule ⟨s, L, h⟩ k none →
        ∃ k₁ es eh, SubRun rule s h k₁ es eh ∧
          ((L = [] ∧ k = k₁) ∨
           (∃ bit L', L = bit :: L' ∧ ∃ k₂, k = k₁ + k₂ ∧
             Runs rule ⟨es, L', 2 * eh + bit.toNat⟩ k₂ none)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro rule s L h hr
    rcases hd : decodeStepFast rule s (Nat.testBit h 0) with ⟨ns, w, isOut⟩
    cases isOut
    · have hs : step rule ⟨s, L, h⟩ = some ⟨ns, w :: L, h / 2⟩ := by
        rw [step_eq_decodeFast, hd]; rfl
      obtain ⟨t, rfl, hrt⟩ := runs_of_step_some_none hs hr
      obtain ⟨t₁, es₁, eh₁, hsub₁, htail₁⟩ := ih t (by omega) hrt
      rcases htail₁ with ⟨hLw, _⟩ | ⟨bit, L', hLw, t₂, rfl, hrt₂⟩
      · cases hLw
      · injection hLw with hbw hLL; subst hbw; subst hLL
        have ht1pos := subRun_pos hsub₁
        obtain ⟨u₁, es₂, eh₂, hsub₂, htail₂⟩ := ih t₂ (by omega) hrt₂
        refine ⟨1 + t₁ + u₁, es₂, eh₂, subRun_inF hd hsub₁ hsub₂, ?_⟩
        rcases htail₂ with ⟨rfl, rfl⟩ | ⟨bit2, L2, rfl, u₂, rfl, hru₂⟩
        · exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr ⟨bit2, L2, rfl, u₂, by omega, hru₂⟩
    · have hsub := subRun_outF hd
      have hs : step rule ⟨s, L, h⟩ = outward ns (2 * (h / 2) + w.toNat) L := by
        rw [step_eq_decodeFast, hd]; rfl
      cases L with
      | nil =>
        have hk := (runs_of_step_none hs hr).1
        exact ⟨1, ns, 2 * (h / 2) + w.toNat, hsub, Or.inl ⟨rfl, hk⟩⟩
      | cons bit L' =>
        obtain ⟨t, rfl, hrt⟩ := runs_of_step_some_none hs hr
        exact ⟨1, ns, 2 * (h / 2) + w.toNat, hsub, Or.inr ⟨bit, L', rfl, t, by omega, hrt⟩⟩

lemma runs_none_to_subRun {rule : ℕ} {s : Bool} {h k : ℕ}
    (hr : Runs rule ⟨s, [], h⟩ k none) :
    ∃ es eh, SubRun rule s h k es eh := by
  obtain ⟨k₁, es, eh, hsub, htail⟩ := runs_none_decomp k hr
  rcases htail with ⟨_, rfl⟩ | ⟨_, _, hnil, _⟩
  · exact ⟨es, eh, hsub⟩
  · cases hnil

lemma subRun_invF {rule : ℕ} {s : Bool} {h k : ℕ} {es : Bool} {eh : ℕ}
    (hr : SubRun rule s h k es eh) :
    let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit h 0)
    if isOut then k = 1 ∧ es = ns ∧ eh = 2 * (h / 2) + w.toNat
    else ∃ k₁ es₁ eh₁ k₂, k = 1 + k₁ + k₂ ∧
      SubRun rule ns (h / 2) k₁ es₁ eh₁ ∧
      SubRun rule es₁ (2 * eh₁ + w.toNat) k₂ es eh := by
  rcases hd : decodeStepFast rule s (Nat.testBit h 0) with ⟨ns, w, isOut⟩
  simp only []
  cases isOut
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : step rule ⟨s, [], h⟩ = some ⟨ns, [w], h / 2⟩ := by
      rw [step_eq_decodeFast, hd]; rfl
    obtain ⟨t, hk, hrt⟩ := runs_of_step_some_none hs (hr [])
    obtain ⟨k₁, es₁, eh₁, hsub₁, htail₁⟩ := runs_none_decomp t hrt
    rcases htail₁ with ⟨hnil, _⟩ | ⟨bit, L', hcons, k₂, ht, hrt₂⟩
    · cases hnil
    · injection hcons with hbw hL'; subst hbw; subst hL'
      obtain ⟨es₂, eh₂, hsub₂⟩ := runs_none_to_subRun hrt₂
      have hcomb := subRun_inF hd hsub₁ hsub₂
      obtain ⟨_, rfl, rfl⟩ := subRun_det hcomb hr
      exact ⟨k₁, es₁, eh₁, k₂, by omega, hsub₁, hsub₂⟩
  · simp only [↓reduceIte]
    exact subRun_det hr (subRun_outF hd)

def evalSubFuel : ℕ → ℕ → Bool → ℕ → Option (ℕ × Bool × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, rule, s, h =>
    let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit h 0)
    if isOut then some (1, ns, 2 * (Nat.shiftRight h 1) + w.toNat)
    else
      match evalSubFuel fuel rule ns (Nat.shiftRight h 1) with
      | none => none
      | some (k₁, es₁, eh₁) =>
        match evalSubFuel fuel rule es₁ (2 * eh₁ + w.toNat) with
        | none => none
        | some (k₂, es, eh) => some (1 + k₁ + k₂, es, eh)

lemma evalSubFuel_sound :
    ∀ fuel rule s h k es eh,
      evalSubFuel fuel rule s h = some (k, es, eh) → SubRun rule s h k es eh := by
  intro fuel
  induction fuel with
  | zero => intros _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro rule s h k es eh hev
    unfold evalSubFuel at hev
    rcases hd : decodeStepFast rule s (Nat.testBit h 0) with ⟨ns, w, isOut⟩
    simp only [hd, shiftRight_1] at hev
    cases isOut
    · simp only [Bool.false_eq_true, ↓reduceIte] at hev
      rcases hev1 : evalSubFuel f rule ns (h / 2) with _ | ⟨k₁, es₁, eh₁⟩
      · simp [hev1] at hev
      · simp only [hev1] at hev
        rcases hev2 : evalSubFuel f rule es₁ (2 * eh₁ + w.toNat) with _ | ⟨k₂, es₂, eh₂⟩
        · simp [hev2] at hev
        · simp only [hev2, Option.some.injEq, Prod.mk.injEq] at hev
          obtain ⟨rfl, rfl, rfl⟩ := hev
          exact subRun_inF hd (ih _ _ _ _ _ _ hev1) (ih _ _ _ _ _ _ hev2)
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl, rfl⟩ := hev
      exact subRun_outF hd

def bitlenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => bitlenAux fuel (Nat.shiftRight n 1) + 1

def bitlen (n : ℕ) : ℕ := bitlenAux 16 n

def keyIdx4 (s : Bool) (r4 : ℕ) : ℕ := (if s then 4 else 0) + r4

lemma keyIdx4_false (r4 : ℕ) : keyIdx4 false r4 = r4 := Nat.zero_add r4

lemma keyIdx4_lt {s : Bool} {r4 : ℕ} (hr : r4 < 4) : keyIdx4 s r4 < 8 := by
  interval_cases r4 <;> cases s <;> decide

lemma keyIdx4_s {s : Bool} {r4 : ℕ} (hr : r4 < 4) : Nat.ble 4 (keyIdx4 s r4) = s := by
  interval_cases r4 <;> cases s <;> decide

lemma keyIdx4_r4 {s : Bool} {r4 : ℕ} (hr : r4 < 4) : Nat.land (keyIdx4 s r4) 3 = r4 := by
  interval_cases r4 <;> cases s <;> decide

def allRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allRange n f && f n

lemma allRange_iff (n : ℕ) (f : ℕ → Bool) :
    allRange n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allRange]
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

structure Arr8 (α : Type) where
  (e0 e1 e2 e3 e4 e5 e6 e7 : α)

def Arr8.get {α : Type} (a : Arr8 α) : ℕ → α
  | 0 => a.e0 | 1 => a.e1 | 2 => a.e2 | 3 => a.e3
  | 4 => a.e4 | 5 => a.e5 | 6 => a.e6 | _ => a.e7

def buildArr8 {α : Type} (f : ℕ → α) : Arr8 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

lemma buildArr8_get {α : Type} (f : ℕ → α) {k : ℕ} (hk : k < 8) :
    (buildArr8 f).get k = f k := by
  interval_cases k <;> rfl

lemma testBit_byte (r1 k eo : ℕ) (heo : eo < 8) :
    Nat.testBit (Nat.land (Nat.shiftRight r1 (8 * k)) 0xff) eo =
      Nat.testBit r1 (8 * k + eo) := by
  change Nat.testBit ((r1 >>> (8 * k)) &&& 0xff) eo = Nat.testBit r1 (8 * k + eo)
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hff : Nat.testBit 0xff eo = true := by interval_cases eo <;> decide
  rw [hff, Bool.and_true]

lemma mask_subset_testBit {a b eo : ℕ}
    (hsub : Nat.beq (Nat.land a b) a = true) (ha : Nat.testBit a eo = true) :
    Nat.testBit b eo = true := by
  have heq : a &&& b = a := Nat.eq_of_beq_eq_true hsub
  have ht : Nat.testBit (a &&& b) eo = Nat.testBit a eo := congrArg (fun x => Nat.testBit x eo) heq
  rw [Nat.testBit_and, ha, Bool.true_and] at ht
  exact ht

lemma mask_zero_testBit_false {a eo : ℕ} (hz : Nat.beq a 0 = true) :
    Nat.testBit a eo = false := by
  have heq : a = 0 := Nat.eq_of_beq_eq_true hz
  subst heq; simp

lemma low4_all_true {m : ℕ} (hm : Nat.beq (Nat.land m 0xf) 0xf = true) {r4 : ℕ} (hr : r4 < 4) :
    Nat.testBit m r4 = true := by
  have heq : m &&& 0xf = 0xf := Nat.eq_of_beq_eq_true hm
  have ht : Nat.testBit (m &&& 0xf) r4 = Nat.testBit 0xf r4 := congrArg (fun x => Nat.testBit x r4) heq
  rw [Nat.testBit_and] at ht
  have hf : Nat.testBit 0xf r4 = true := by interval_cases r4 <;> decide
  rw [hf] at ht
  cases hm_b : Nat.testBit m r4 <;> simp_all

lemma linear_lt_pow12 : ∀ j : ℕ, 8 * j + 116 ≤ 2 ^ (j + 12) := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j + 1 + 12 = (j + 12) + 1 by omega, Nat.pow_succ]; omega

lemma quad_max_le_pow : ∀ j : ℕ, 4 * (j + 8) * (j + 8) + 40 * (j + 8) + 128 ≤ 2 ^ (j + 12) := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    have hlin := linear_lt_pow12 j
    have hexp : 4 * (j + 1 + 8) * (j + 1 + 8) + 40 * (j + 1 + 8) + 128 =
        (4 * (j + 8) * (j + 8) + 40 * (j + 8) + 128) + (8 * j + 108) := by ring
    rw [hexp, show j + 1 + 12 = (j + 12) + 1 by omega, Nat.pow_succ]; omega

lemma poly_le_exp_bound {p q u m : ℕ}
    (hp : p ≤ 4) (hq : q ≤ 40) (hu : u ≤ 125)
    (h3 : p * 3 * 3 + q * 3 + u ≤ 125)
    (h4 : p * 4 * 4 + q * 4 + u ≤ 253)
    (h5 : p * 5 * 5 + q * 5 + u ≤ 509)
    (h6 : p * 6 * 6 + q * 6 + u ≤ 1021)
    (h7 : p * 7 * 7 + q * 7 + u ≤ 2045)
    (hm : 3 ≤ m) :
    p * m * m + q * m + u ≤ 2 ^ (m + 4) - 3 := by
  by_cases hlt8 : m < 8
  · interval_cases m <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 8 := ⟨m - 8, by omega⟩
    have hdom := quad_max_le_pow j
    have hle : p * (j + 8) * (j + 8) + q * (j + 8) + u + 3 ≤
        4 * (j + 8) * (j + 8) + 40 * (j + 8) + 125 + 3 := by gcongr
    have heq : j + 8 + 4 = j + 12 := by omega
    rw [heq]; omega

def checkAct0Cached (rule halt0 act0 act1 r1 : ℕ) (ev0 : Arr8 (Option (ℕ × Bool × ℕ))) : Bool :=
  allRange 8 fun k =>
    if !(Nat.testBit act0 k) then true
    else
      let s := Nat.ble 4 k
      let r4 := Nat.land k 3
      if Nat.testBit halt0 k then
        match ev0.get k with | some _ => true | none => false
      else
        let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit r4 0)
        if isOut then false
        else
          let kSub := keyIdx4 ns (Nat.shiftRight r4 1)
          Nat.testBit act0 kSub &&
          (if !(Nat.testBit halt0 kSub) then true
           else
             match ev0.get kSub with
             | none => false
             | some (_, es1, eh1) =>
               let q2 := 2 * (Nat.shiftRight eh1 2) + Nat.land (Nat.shiftRight eh1 1) 1
               let r4_2 := 2 * (Nat.land eh1 1) + w.toNat
               let k2 := keyIdx4 es1 r4_2
               if Nat.beq q2 0 then Nat.testBit act0 k2 && !(Nat.testBit halt0 k2)
               else Nat.testBit act1 k2 && Nat.beq (Nat.land (Nat.shiftRight r1 (8 * k2)) 0xff) 0)

def decodePolyOne (sw : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  if Nat.beq sw 0 then (1, 0, 0, 0, 1)
  else
    (Nat.land (Nat.shiftRight sw 1) 0xf,
     Nat.land (Nat.shiftRight sw 5) 0x1f,
     Nat.land (Nat.shiftRight sw 10) 0xf,
     Nat.land (Nat.shiftRight sw 14) 0x7f,
     Nat.land (Nat.shiftRight sw 21) 0xff)

def unpackPolyAll (cert : ℕ) : Arr8 (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let c0 := Nat.shiftRight cert 90
  let c1 := Nat.shiftRight c0 29; let c2 := Nat.shiftRight c1 29; let c3 := Nat.shiftRight c2 29
  let c4 := Nat.shiftRight c3 29; let c5 := Nat.shiftRight c4 29; let c6 := Nat.shiftRight c5 29; let c7 := Nat.shiftRight c6 29
  ⟨decodePolyOne (Nat.land c0 0x1fffffff), decodePolyOne (Nat.land c1 0x1fffffff),
   decodePolyOne (Nat.land c2 0x1fffffff), decodePolyOne (Nat.land c3 0x1fffffff),
   decodePolyOne (Nat.land c4 0x1fffffff), decodePolyOne (Nat.land c5 0x1fffffff),
   decodePolyOne (Nat.land c6 0x1fffffff), decodePolyOne (Nat.land c7 0x1fffffff)⟩

def decodeExpOne (sw : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.land sw 0x7f, Nat.land (Nat.shiftRight sw 7) 0xff, Nat.land (Nat.shiftRight sw 15) 0xff, Nat.land (Nat.shiftRight sw 23) 0x1ff)

def unpackExpAll (cert : ℕ) : Arr8 (ℕ × ℕ × ℕ × ℕ) :=
  let c0 := Nat.shiftRight cert 90
  let c1 := Nat.shiftRight c0 32; let c2 := Nat.shiftRight c1 32; let c3 := Nat.shiftRight c2 32
  let c4 := Nat.shiftRight c3 32; let c5 := Nat.shiftRight c4 32; let c6 := Nat.shiftRight c5 32; let c7 := Nat.shiftRight c6 32
  ⟨decodeExpOne (Nat.land c0 0xffffffff), decodeExpOne (Nat.land c1 0xffffffff),
   decodeExpOne (Nat.land c2 0xffffffff), decodeExpOne (Nat.land c3 0xffffffff),
   decodeExpOne (Nat.land c4 0xffffffff), decodeExpOne (Nat.land c5 0xffffffff),
   decodeExpOne (Nat.land c6 0xffffffff), decodeExpOne (Nat.land c7 0xffffffff)⟩

def checkPoly (rule cert : ℕ) : Bool :=
  let halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
  let act0 := Nat.land (Nat.shiftRight cert 10) 0xff
  let act1 := Nat.land (Nat.shiftRight cert 18) 0xff
  let r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
  let sl := unpackPolyAll cert
  let ev0 := buildArr8 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 20 rule (Nat.ble 4 k) (Nat.land k 3)
    else none
  let W (k m : ℕ) : ℕ := let (a, b, _, _, _) := sl.get k; a * m + b
  let T (k m : ℕ) : ℕ := let (_, _, p, q, u) := sl.get k; p * m * m + q * m + u
  Nat.beq (Nat.land act0 0xf) 0xf && Nat.beq (Nat.land act1 0xf) 0xf &&
  checkAct0Cached rule halt0 act0 act1 r1 ev0 &&
  (allRange 8 fun k =>
    if !(Nat.testBit act1 k) then true
    else
      let s := Nat.ble 4 k
      let r4 := Nat.land k 3
      let (ak, bk, pk, qk, uk) := sl.get k
      let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit r4 0)
      let rkMask := Nat.land (Nat.shiftRight r1 (8 * k)) 0xff
      if isOut then
        let eo := keyIdx4 ns (2 * (Nat.shiftRight r4 1) + w.toNat)
        Nat.testBit rkMask eo && Nat.ble 1 ak && Nat.ble 1 (pk + qk + uk)
      else
        (allRange 2 fun bit =>
          let r4Sub := 2 * bit + Nat.shiftRight r4 1
          let k1 := keyIdx4 ns r4Sub
          Nat.testBit act0 k1 &&
          (if !(Nat.testBit halt0 k1) then true
           else
             match ev0.get k1 with
             | none => false
             | some (t1, es1, eh1) =>
               let q2 := 2 * (Nat.shiftRight eh1 2) + Nat.land (Nat.shiftRight eh1 1) 1
               let r4_2 := 2 * (Nat.land eh1 1) + w.toNat
               let k2 := keyIdx4 es1 r4_2
               if Nat.beq q2 0 then
                 Nat.testBit act0 k2 &&
                 (if !(Nat.testBit halt0 k2) then true
                  else
                    match ev0.get k2 with
                    | none => false
                    | some (t2, es2, eh2) =>
                      let eo := keyIdx4 es2 (Nat.land eh2 3)
                      Nat.testBit rkMask eo && Nat.ble (Nat.shiftRight eh2 2 + 1) (Nat.shiftLeft 1 (W k 1)) && Nat.ble (1 + t1 + t2) (T k 1))
               else
                 let m2 := bitlen (Nat.shiftRight eh1 2) + 1
                 let rk2Mask := Nat.land (Nat.shiftRight r1 (8 * k2)) 0xff
                 Nat.ble (q2 + 1) (Nat.shiftLeft 1 m2) && Nat.testBit act1 k2 &&
                 (if Nat.beq rk2Mask 0 then true
                  else Nat.beq (Nat.land rk2Mask rkMask) rk2Mask && Nat.ble (W k2 m2) (W k 1) && Nat.ble (1 + t1 + T k2 m2) (T k 1)))) &&
        (allRange 2 fun bit =>
          let r4Sub := 2 * bit + Nat.shiftRight r4 1
          let k1 := keyIdx4 ns r4Sub
          let (a1, b1, p1, q1, u1) := sl.get k1
          let rk1Mask := Nat.land (Nat.shiftRight r1 (8 * k1)) 0xff
          Nat.testBit act1 k1 &&
          (allRange 8 fun eo1 =>
            if !(Nat.testBit rk1Mask eo1) then true
            else
              let es1 := Nat.ble 4 eo1
              let ep4_1 := Nat.land eo1 3
              let r4_2 := 2 * (Nat.land ep4_1 1) + w.toNat
              let k2 := keyIdx4 es1 r4_2
              let rk2Mask := Nat.land (Nat.shiftRight r1 (8 * k2)) 0xff
              Nat.testBit act1 k2 &&
              (if Nat.beq rk2Mask 0 then true
               else
                 let (a2, b2, p2, q2c, u2) := sl.get k2
                 let c0 := a1 + b1 + 1
                 let lp := p1 + p2 * a1 * a1
                 let lq := (2 * p1 + q1) + 2 * p2 * a1 * c0 + q2c * a1
                 let lr := 1 + (p1 + q1 + u1) + (p2 * c0 * c0 + q2c * c0 + u2)
                 Nat.beq (Nat.land rk2Mask rkMask) rk2Mask &&
                 Nat.ble (a2 * a1) ak &&
                 Nat.ble (a2 * c0 + b2) (2 * ak + bk) &&
                 Nat.ble lp pk &&
                 Nat.ble lq (4 * pk + qk) &&
                 Nat.ble lr (4 * pk + 2 * qk + uk))))) &&
  (allRange 2 fun r4 =>
    if !(Nat.testBit halt0 r4) then true
    else match ev0.get r4 with | some (t0, _, _) => Nat.ble t0 17 | none => false) &&
  (allRange 4 fun r4 =>
    (if !(Nat.testBit halt0 r4) then true
     else match ev0.get r4 with | some (t0, _, _) => Nat.ble t0 31 | none => false) &&
    (if Nat.beq (Nat.land (Nat.shiftRight r1 (8 * r4)) 0xff) 0 then true
     else
       let (_, _, pk, qk, uk) := sl.get r4
       Nat.ble (T r4 1) 49 && Nat.ble (T r4 2) 71 &&
       Nat.ble pk 4 && Nat.ble qk 40 && Nat.ble uk 125 &&
       Nat.ble (T r4 3) 125 && Nat.ble (T r4 4) 253 && Nat.ble (T r4 5) 509 &&
       Nat.ble (T r4 6) 1021 && Nat.ble (T r4 7) 2045))

def checkExp (rule cert : ℕ) : Bool :=
  let halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
  let act0 := Nat.land (Nat.shiftRight cert 10) 0xff
  let act1 := Nat.land (Nat.shiftRight cert 18) 0xff
  let r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
  let sl := unpackExpAll cert
  let ev0 := buildArr8 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 20 rule (Nat.ble 4 k) (Nat.land k 3)
    else none
  Nat.beq (Nat.land act0 0xf) 0xf && Nat.beq (Nat.land act1 0xf) 0xf &&
  checkAct0Cached rule halt0 act0 act1 r1 ev0 &&
  (allRange 8 fun k =>
    if !(Nat.testBit act1 k) then true
    else
      let s := Nat.ble 4 k
      let r4 := Nat.land k 3
      let (t1k, t2k, ck, bbk) := sl.get k
      let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit r4 0)
      let rkMask := Nat.land (Nat.shiftRight r1 (8 * k)) 0xff
      (if !(Nat.beq rkMask 0) then Nat.ble 1 t1k && Nat.ble 1 t2k && Nat.ble 65 (ck + bbk) else true) &&
      (if isOut then
         let eo := keyIdx4 ns (2 * (Nat.shiftRight r4 1) + w.toNat)
         Nat.testBit rkMask eo && Nat.ble 1 t1k && Nat.ble 1 t2k && Nat.ble 65 (ck + bbk)
       else
         (allRange 2 fun bit =>
           let r4Sub := 2 * bit + Nat.shiftRight r4 1
           let k1 := keyIdx4 ns r4Sub
           Nat.testBit act0 k1 &&
           (if !(Nat.testBit halt0 k1) then true
            else
              match ev0.get k1 with
              | none => false
              | some (t1v, es1, eh1) =>
                let q2 := 2 * (Nat.shiftRight eh1 2) + Nat.land (Nat.shiftRight eh1 1) 1
                let r4_2 := 2 * (Nat.land eh1 1) + w.toNat
                let k2 := keyIdx4 es1 r4_2
                if Nat.beq q2 0 then
                  Nat.testBit act0 k2 &&
                  (if !(Nat.testBit halt0 k2) then true
                   else
                     match ev0.get k2 with
                     | none => false
                     | some (t2v, es2, eh2) =>
                       let eo := keyIdx4 es2 (Nat.land eh2 3)
                       Nat.testBit rkMask eo && Nat.ble (Nat.shiftRight eh2 2 + 1) 2 && Nat.ble (1 + t1v + t2v) t1k)
                else
                  let m2 := bitlen (Nat.shiftRight eh1 2) + 1
                  let rk2Mask := Nat.land (Nat.shiftRight r1 (8 * k2)) 0xff
                  let (t1_2, _, _, _) := sl.get k2
                  Nat.ble (q2 + 1) (Nat.shiftLeft 1 m2) && Nat.testBit act1 k2 &&
                  (if Nat.beq rk2Mask 0 then true
                   else Nat.beq (Nat.land rk2Mask rkMask) rk2Mask && Nat.ble m2 1 && Nat.ble (1 + t1v + t1_2) t1k))) &&
         (allRange 2 fun bit =>
           let r4Sub := 2 * bit + Nat.shiftRight r4 1
           let k1 := keyIdx4 ns r4Sub
           let (t1_1, t2_1, c1, bb1) := sl.get k1
           let rk1Mask := Nat.land (Nat.shiftRight r1 (8 * k1)) 0xff
           Nat.testBit act1 k1 &&
           (allRange 8 fun eo1 =>
             if !(Nat.testBit rk1Mask eo1) then true
             else
               let es1 := Nat.ble 4 eo1
               let ep4_1 := Nat.land eo1 3
               let r4_2 := 2 * (Nat.land ep4_1 1) + w.toNat
               let k2 := keyIdx4 es1 r4_2
               let (_, t2_2, c2, bb2) := sl.get k2
               let rk2Mask := Nat.land (Nat.shiftRight r1 (8 * k2)) 0xff
               Nat.testBit act1 k2 &&
               (if Nat.beq rk2Mask 0 then true
                else
                  Nat.beq (Nat.land rk2Mask rkMask) rk2Mask &&
                  Nat.ble (1 + t1_1 + t2_2) t2k &&
                  Nat.ble (1 + t2_1 + c2 + bb2) (ck + bbk) &&
                  Nat.ble (c1 + 2 * c2) (2 * ck) &&
                  Nat.ble (c1 + 2 * c2 + 1 + bb1 + bb2) (2 * ck + bbk + 64)))))) &&
  (allRange 2 fun r4 =>
    if !(Nat.testBit halt0 r4) then true
    else match ev0.get r4 with | some (t0, _, _) => Nat.ble t0 17 | none => false) &&
  (allRange 4 fun r4 =>
    (if !(Nat.testBit halt0 r4) then true
     else match ev0.get r4 with | some (t0, _, _) => Nat.ble t0 31 | none => false) &&
    (if Nat.beq (Nat.land (Nat.shiftRight r1 (8 * r4)) 0xff) 0 then true
     else
       let (t1k, t2k, ck, bbk) := sl.get r4
       Nat.ble t1k 49 && Nat.ble t2k 71 && Nat.ble ck 128 && Nat.ble (ck + bbk) 189))

lemma eh1_step_decomp (eh1 : ℕ) (w : Bool) :
    2 * eh1 + w.toNat =
      4 * (2 * (Nat.shiftRight eh1 2) + Nat.land (Nat.shiftRight eh1 1) 1) +
      (2 * (Nat.land eh1 1) + w.toNat) ∧
    2 * (Nat.land eh1 1) + w.toNat < 4 := by
  rw [shiftRight_2, shiftRight_1, land_eq_mod_2, land_eq_mod_2]
  have bw : w.toNat ≤ 1 := by cases w <;> decide
  omega

lemma h4_mod2 (q r4 : ℕ) : Nat.testBit (4 * q + r4) 0 = Nat.testBit r4 0 := by
  rw [testBit_zero_eq, testBit_zero_eq]
  have : (4 * q + r4) % 2 = r4 % 2 := by omega
  rw [this]

lemma h4_div2 (q r4 : ℕ) : (4 * q + r4) / 2 = 2 * q + Nat.shiftRight r4 1 := by
  rw [shiftRight_1]; omega

-- Shared m=0 soundness step extracted as a reusable lemma for both checkPoly and checkExp!
lemma act0_inv_step
    {rule halt0 act0 act1 r1 : ℕ}
    {ev0 : Arr8 (Option (ℕ × Bool × ℕ))}
    (hev0_def : ev0 = buildArr8 fun k =>
      if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 20 rule (Nat.ble 4 k) (Nat.land k 3)
      else none)
    (h_act0 : checkAct0Cached rule halt0 act0 act1 r1 ev0 = true)
    {s : Bool} {r4 kSteps : ℕ} {es : Bool} {eh : ℕ}
    (hr4 : r4 < 4)
    (hsub : SubRun rule s r4 kSteps es eh)
    (hact0_k : Nat.testBit act0 (keyIdx4 s r4) = true)
    (ih0 : ∀ k' < kSteps, ∀ ns r4', r4' < 4 → ∀ es' eh',
      SubRun rule ns r4' k' es' eh' → Nat.testBit act0 (keyIdx4 ns r4') = true →
        Nat.testBit halt0 (keyIdx4 ns r4') = true ∧ evalSubFuel 20 rule ns r4' = some (k', es', eh'))
    (ih1 : ∀ k' < kSteps, ∀ m' ≥ 1, ∀ ns q' r4', r4' < 4 → q' < 2 ^ m' → ∀ es' eh',
      SubRun rule ns (4 * q' + r4') k' es' eh' → Nat.testBit act1 (keyIdx4 ns r4') = true →
        Nat.testBit r1 (8 * keyIdx4 ns r4' + keyIdx4 es' (eh' % 4)) = true) :
    Nat.testBit halt0 (keyIdx4 s r4) = true ∧
    evalSubFuel 20 rule s r4 = some (kSteps, es, eh) := by
  rw [checkAct0Cached, allRange_iff] at h_act0
  have hk_lt : keyIdx4 s r4 < 8 := keyIdx4_lt hr4
  have hk_s : Nat.ble 4 (keyIdx4 s r4) = s := keyIdx4_s hr4
  have hk_r4 : Nat.land (keyIdx4 s r4) 3 = r4 := keyIdx4_r4 hr4
  have hc0 := h_act0 (keyIdx4 s r4) hk_lt
  dsimp only [] at hc0
  rw [hact0_k] at hc0
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk_s, hk_r4] at hc0
  cases hh0 : Nat.testBit halt0 (keyIdx4 s r4) with
  | true =>
    rw [hh0] at hc0
    simp only [↓reduceIte] at hc0
    have hev_eq : ev0.get (keyIdx4 s r4) = evalSubFuel 20 rule s r4 := by
      rw [hev0_def, buildArr8_get _ hk_lt]; simp [hact0_k, hh0, hk_s, hk_r4]
    rw [hev_eq] at hc0
    cases hev : evalSubFuel 20 rule s r4 with
    | none => rw [hev] at hc0; cases hc0
    | some val =>
      rcases val with ⟨t0, es0, eh0⟩
      obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub (evalSubFuel_sound 20 _ _ _ _ _ _ hev)
      exact ⟨rfl, rfl⟩
  | false =>
    rw [hh0] at hc0
    simp only [Bool.false_eq_true, ↓reduceIte] at hc0
    have hinv := subRun_invF hsub
    rcases hd : decodeStepFast rule s (Nat.testBit r4 0) with ⟨ns, w, isOut⟩
    rw [hd] at hc0 hinv
    cases isOut
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc0 hinv
      rcases hc0 with ⟨hact0_sub, hc0_rest⟩
      obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
      have hk1_pos := subRun_pos hsub₁
      have hk2_pos := subRun_pos hsub₂
      have hr4_div_lt : r4 / 2 < 4 := by omega
      rw [shiftRight_1] at hact0_sub hc0_rest
      obtain ⟨hhalt_sub, hev_sub⟩ := ih0 k₁ (by omega) ns (r4 / 2) hr4_div_lt es₁ eh₁ hsub₁ hact0_sub
      rw [hhalt_sub] at hc0_rest
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc0_rest
      have hev_sub_get : ev0.get (keyIdx4 ns (r4 / 2)) = some (k₁, es₁, eh₁) := by
        have hlt_sub : keyIdx4 ns (r4 / 2) < 8 := keyIdx4_lt hr4_div_lt
        rw [hev0_def, buildArr8_get _ hlt_sub]
        simp [hact0_sub, hhalt_sub, keyIdx4_s hr4_div_lt, keyIdx4_r4 hr4_div_lt, hev_sub]
      rw [hev_sub_get] at hc0_rest
      dsimp only [] at hc0_rest
      obtain ⟨hdecomp2, hr4_2_lt⟩ := eh1_step_decomp eh₁ w
      set q2 := 2 * Nat.shiftRight eh₁ 2 + Nat.land (Nat.shiftRight eh₁ 1) 1
      set r4_2 := 2 * Nat.land eh₁ 1 + w.toNat
      rw [hdecomp2] at hsub₂
      by_cases hq2 : q2 = 0
      · have hbq2 : Nat.beq q2 0 = true := beq_eq_decide q2 0 ▸ decide_eq_true hq2
        rw [hbq2] at hc0_rest
        simp only [↓reduceIte, Bool.and_eq_true] at hc0_rest
        rw [hq2] at hsub₂
        obtain ⟨hh2, _⟩ := ih0 k₂ (by omega) es₁ r4_2 hr4_2_lt es eh (by simpa using hsub₂) hc0_rest.1
        rw [hh2] at hc0_rest; exact absurd hc0_rest.2 (by decide)
      · have hbq2 : Nat.beq q2 0 = false := by rw [beq_eq_decide]; exact decide_eq_false hq2
        rw [hbq2] at hc0_rest
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc0_rest
        have hr1_hit := ih1 k₂ (by omega) (Nat.log2 q2 + 1) (by omega) es₁ q2 r4_2 hr4_2_lt
          Nat.lt_log2_self es eh hsub₂ hc0_rest.1
        have hzero := mask_zero_testBit_false (eo := keyIdx4 es (eh % 4)) hc0_rest.2
        rw [testBit_byte _ _ _ (keyIdx4_lt (by omega)), hr1_hit] at hzero
        cases hzero
    · simp at hc0

def WpolyVal (sl : Arr8 (ℕ × ℕ × ℕ × ℕ × ℕ)) (k m : ℕ) : ℕ :=
  let (a, b, _, _, _) := sl.get k; a * m + b

def TpolyVal (sl : Arr8 (ℕ × ℕ × ℕ × ℕ × ℕ)) (k m : ℕ) : ℕ :=
  let (_, _, p, q, u) := sl.get k; p * m * m + q * m + u

lemma checkPoly_inv {rule cert : ℕ} (hchk : checkPoly rule cert = true) :
    let halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
    let act0 := Nat.land (Nat.shiftRight cert 10) 0xff
    let act1 := Nat.land (Nat.shiftRight cert 18) 0xff
    let r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
    let sl := unpackPolyAll cert
    ∀ kSteps : ℕ, ∀ m : ℕ, ∀ s : Bool, ∀ q r4 : ℕ, r4 < 4 → q < 2 ^ m →
      ∀ es : Bool, ∀ eh : ℕ, SubRun rule s (4 * q + r4) kSteps es eh →
        (m = 0 → Nat.testBit act0 (keyIdx4 s r4) = true →
          Nat.testBit halt0 (keyIdx4 s r4) = true ∧
          evalSubFuel 20 rule s r4 = some (kSteps, es, eh)) ∧
        (1 ≤ m → Nat.testBit act1 (keyIdx4 s r4) = true →
          Nat.testBit r1 (8 * keyIdx4 s r4 + keyIdx4 es (eh % 4)) = true ∧
          eh / 4 < 2 ^ WpolyVal sl (keyIdx4 s r4) m ∧
          kSteps ≤ TpolyVal sl (keyIdx4 s r4) m) := by
  unfold checkPoly at hchk
  dsimp only [] at hchk ⊢
  set halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
  set act0 := Nat.land (Nat.shiftRight cert 10) 0xff
  set act1 := Nat.land (Nat.shiftRight cert 18) 0xff
  set r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
  set sl := unpackPolyAll cert
  set ev0 := buildArr8 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 20 rule (Nat.ble 4 k) (Nat.land k 3)
    else none
  set W := WpolyVal sl
  set T := TpolyVal sl
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, h_act0⟩, h_act1⟩, _⟩, _⟩
  rw [allRange_iff] at h_act1
  intro kSteps
  induction kSteps using Nat.strong_induction_on with
  | h kSteps ih =>
    intro m s q r4 hr4 hqm es eh hsub
    have hk_lt : keyIdx4 s r4 < 8 := keyIdx4_lt hr4
    have hk_s : Nat.ble 4 (keyIdx4 s r4) = s := keyIdx4_s hr4
    have hk_r4 : Nat.land (keyIdx4 s r4) 3 = r4 := keyIdx4_r4 hr4
    have heo_lt : keyIdx4 es (eh % 4) < 8 := keyIdx4_lt (by omega)
    constructor
    · intro hm0 hact0_k
      subst hm0
      have hq0 : q = 0 := by simpa using hqm
      subst hq0
      exact act0_inv_step rfl h_act0 hr4 (by simpa using hsub) hact0_k
        (fun k' hk' ns r4' hr4' es' eh' hs' ha' =>
          (ih k' hk' 0 ns 0 r4' hr4' (by decide) es' eh' (by simpa using hs')).1 rfl ha')
        (fun k' hk' m' hm' ns q' r4' hr4' hq' es' eh' hs' ha' =>
          ((ih k' hk' m' ns q' r4' hr4' hq' es' eh' hs').2 hm' ha').1)
    · intro hm1 hact1_k
      have hc1 := h_act1 (keyIdx4 s r4) hk_lt
      rw [hact1_k] at hc1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk_s, hk_r4] at hc1
      rcases hsl_k : sl.get (keyIdx4 s r4) with ⟨ak, bk, pk, qk, uk⟩
      rw [hsl_k] at hc1
      dsimp only [] at hc1
      have hinv := subRun_invF hsub
      rw [h4_mod2, h4_div2 q r4] at hinv
      rcases hd : decodeStepFast rule s (Nat.testBit r4 0) with ⟨ns, w, isOut⟩
      rw [hd] at hc1 hinv
      cases isOut
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc1 hinv
        rcases hc1 with ⟨hc1_m1, hc1_m2⟩
        rw [allRange_iff] at hc1_m1 hc1_m2
        obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
        have hk1_pos := subRun_pos hsub₁
        have hk2_pos := subRun_pos hsub₂
        by_cases hm_eq1 : m = 1
        · subst hm_eq1
          have hq_lt2 : q < 2 := by simpa using hqm
          have hc_bit := hc1_m1 q hq_lt2
          simp only [Bool.and_eq_true] at hc_bit
          rcases hc_bit with ⟨hact0_k1, hc_bit_rest⟩
          set r4Sub := 2 * q + Nat.shiftRight r4 1
          have hr4Sub_lt : r4Sub < 4 := by dsimp only [r4Sub]; rw [shiftRight_1]; omega
          obtain ⟨hhalt_k1, hev_k1⟩ := (ih k₁ (by omega) 0 ns 0 r4Sub hr4Sub_lt (by decide) es₁ eh₁ (by simpa using hsub₁)).1 rfl hact0_k1
          rw [hhalt_k1] at hc_bit_rest
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_bit_rest
          have hev_k1_get : ev0.get (keyIdx4 ns r4Sub) = some (k₁, es₁, eh₁) := by
            have hlt1 : keyIdx4 ns r4Sub < 8 := keyIdx4_lt hr4Sub_lt
            rw [buildArr8_get _ hlt1]
            simp [hact0_k1, hhalt_k1, keyIdx4_s hr4Sub_lt, keyIdx4_r4 hr4Sub_lt, hev_k1]
          rw [hev_k1_get] at hc_bit_rest
          dsimp only [] at hc_bit_rest
          obtain ⟨hdecomp2, hr4_2_lt⟩ := eh1_step_decomp eh₁ w
          set q2 := 2 * Nat.shiftRight eh₁ 2 + Nat.land (Nat.shiftRight eh₁ 1) 1
          set r4_2 := 2 * Nat.land eh₁ 1 + w.toNat
          rw [hdecomp2] at hsub₂
          by_cases hq2 : q2 = 0
          · have hbq2 : Nat.beq q2 0 = true := beq_eq_decide q2 0 ▸ decide_eq_true hq2
            rw [hbq2] at hc_bit_rest
            simp only [↓reduceIte, Bool.and_eq_true] at hc_bit_rest
            rw [hq2] at hsub₂
            obtain ⟨hhalt_k2, hev_k2⟩ := (ih k₂ (by omega) 0 es₁ 0 r4_2 hr4_2_lt (by decide) es eh (by simpa using hsub₂)).1 rfl hc_bit_rest.1
            have hc2_rest := hc_bit_rest.2
            rw [hhalt_k2] at hc2_rest
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2_rest
            have hev_k2_get : ev0.get (keyIdx4 es₁ r4_2) = some (k₂, es, eh) := by
              have hlt2 : keyIdx4 es₁ r4_2 < 8 := keyIdx4_lt hr4_2_lt
              rw [buildArr8_get _ hlt2]
              simp [hc_bit_rest.1, hhalt_k2, keyIdx4_s hr4_2_lt, keyIdx4_r4 hr4_2_lt, hev_k2]
            rw [hev_k2_get] at hc2_rest
            simp only [Bool.and_eq_true, Nat.ble_eq, shiftRight_2, shiftLeft_1, land_eq_mod_4] at hc2_rest
            rcases hc2_rest with ⟨⟨hr1_ok, hw_ok⟩, ht_ok⟩
            rw [testBit_byte _ _ _ heo_lt] at hr1_ok
            have hwk1 : W (keyIdx4 s r4) 1 = ak * 1 + bk := by dsimp [W, WpolyVal]; rw [hsl_k]
            have htk1 : T (keyIdx4 s r4) 1 = pk * 1 * 1 + qk * 1 + uk := by dsimp [T, TpolyVal]; rw [hsl_k]
            rw [hwk1, htk1]
            exact ⟨hr1_ok, by omega, by omega⟩
          · have hbq2 : Nat.beq q2 0 = false := by rw [beq_eq_decide]; exact decide_eq_false hq2
            rw [hbq2] at hc_bit_rest
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, shiftLeft_1] at hc_bit_rest
            rcases hc_bit_rest with ⟨⟨hq2_lt, hact1_k2⟩, hc2_mask⟩
            set m2 := bitlen (Nat.shiftRight eh₁ 2) + 1
            obtain ⟨hr1_2, hw_2, ht_2⟩ := (ih k₂ (by omega) m2 es₁ q2 r4_2 hr4_2_lt (by omega) es eh hsub₂).2 (by omega) hact1_k2
            set rk2Mask := Nat.land (Nat.shiftRight r1 (8 * keyIdx4 es₁ r4_2)) 0xff
            cases hz2 : Nat.beq rk2Mask 0 with
            | true =>
              have hfalse := mask_zero_testBit_false (eo := keyIdx4 es (eh % 4)) hz2
              rw [testBit_byte _ _ _ heo_lt, hr1_2] at hfalse; cases hfalse
            | false =>
              rw [hz2] at hc2_mask
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc2_mask
              rcases hc2_mask with ⟨⟨hsub_m, hw_le⟩, ht_le⟩
              have hr1_2_byte : Nat.testBit rk2Mask (keyIdx4 es (eh % 4)) = true := by
                rw [testBit_byte _ _ _ heo_lt]; exact hr1_2
              have hr1_ok_byte := mask_subset_testBit hsub_m hr1_2_byte
              rw [testBit_byte _ _ _ heo_lt] at hr1_ok_byte
              have hwk1 : W (keyIdx4 s r4) 1 = ak * 1 + bk := by dsimp [W, WpolyVal]; rw [hsl_k]
              have htk1 : T (keyIdx4 s r4) 1 = pk * 1 * 1 + qk * 1 + uk := by dsimp [T, TpolyVal]; rw [hsl_k]
              change W (keyIdx4 es₁ r4_2) m2 ≤ ak * 1 + bk at hw_le
              change 1 + k₁ + T (keyIdx4 es₁ r4_2) m2 ≤ pk * 1 * 1 + qk * 1 + uk at ht_le
              rw [hwk1, htk1]
              exact ⟨hr1_ok_byte, lt_of_lt_of_le hw_2 (Nat.pow_le_pow_right (by decide) hw_le), by omega⟩
        · obtain ⟨d_m, rfl⟩ : ∃ d_m, m = d_m + 2 := ⟨m - 2, by omega⟩
          have hq_div_lt : q / 2 < 2 ^ (d_m + 1) := by
            rw [show d_m + 2 = (d_m + 1) + 1 by omega, Nat.pow_succ] at hqm; omega
          have hq_mod_lt : q % 2 < 2 := by omega
          set r4Sub := 2 * (q % 2) + Nat.shiftRight r4 1
          have hr4Sub_lt : r4Sub < 4 := by dsimp only [r4Sub]; rw [shiftRight_1]; omega
          have h1_eq : 2 * q + Nat.shiftRight r4 1 = 4 * (q / 2) + r4Sub := by dsimp only [r4Sub]; omega
          rw [h1_eq] at hsub₁
          have hc_bit := hc1_m2 (q % 2) hq_mod_lt
          simp only [Bool.and_eq_true] at hc_bit
          rcases hc_bit with ⟨hact1_k1, hc_eo1_all⟩
          rw [allRange_iff] at hc_eo1_all
          obtain ⟨hr1_1, hw_1, ht_1⟩ := (ih k₁ (by omega) (d_m + 1) ns (q / 2) r4Sub hr4Sub_lt hq_div_lt es₁ eh₁ hsub₁).2 (by omega) hact1_k1
          set eo1 := keyIdx4 es₁ (eh₁ % 4)
          have heo1_lt : eo1 < 8 := keyIdx4_lt (by omega)
          have hc_eo1 := hc_eo1_all eo1 heo1_lt
          have hrk1_true : Nat.testBit (Nat.land (Nat.shiftRight r1 (8 * keyIdx4 ns r4Sub)) 0xff) eo1 = true := by
            rw [testBit_byte _ _ _ heo1_lt]; exact hr1_1
          rw [hrk1_true] at hc_eo1
          dsimp only [eo1] at hc_eo1
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            keyIdx4_s (by omega : eh₁ % 4 < 4), keyIdx4_r4 (by omega : eh₁ % 4 < 4), Bool.and_eq_true] at hc_eo1
          rcases hc_eo1 with ⟨hact1_k2, hc_eo2_rest⟩
          obtain ⟨hdecomp2, hr4_2_lt⟩ := eh1_step_decomp eh₁ w
          set q2 := 2 * Nat.shiftRight eh₁ 2 + Nat.land (Nat.shiftRight eh₁ 1) 1
          have hr4_2_eq : 2 * Nat.land (eh₁ % 4) 1 + w.toNat = 2 * Nat.land eh₁ 1 + w.toNat := by
            rw [land_eq_mod_2, land_eq_mod_2]; omega
          rw [hr4_2_eq] at hact1_k2 hc_eo2_rest
          set r4_2 := 2 * Nat.land eh₁ 1 + w.toNat
          rw [hdecomp2] at hsub₂
          set w1 := W (keyIdx4 ns r4Sub) (d_m + 1)
          have hq2_lt : q2 < 2 ^ (w1 + 1) := by
            dsimp only [q2]; rw [shiftRight_2, shiftRight_1, land_eq_mod_2, Nat.pow_succ]; omega
          obtain ⟨hr1_2, hw_2, ht_2⟩ := (ih k₂ (by omega) (w1 + 1) es₁ q2 r4_2 hr4_2_lt hq2_lt es eh hsub₂).2 (by omega) hact1_k2
          set rk2Mask := Nat.land (Nat.shiftRight r1 (8 * keyIdx4 es₁ r4_2)) 0xff
          cases hz2 : Nat.beq rk2Mask 0 with
          | true =>
            have hfalse := mask_zero_testBit_false (eo := keyIdx4 es (eh % 4)) hz2
            rw [testBit_byte _ _ _ heo_lt, hr1_2] at hfalse; cases hfalse
          | false =>
            rw [hz2] at hc_eo2_rest
            simp only [Bool.false_eq_true, ↓reduceIte] at hc_eo2_rest
            rcases hsl_1 : sl.get (keyIdx4 ns r4Sub) with ⟨a1, b1, p1, q1, u1⟩
            rcases hsl_2 : sl.get (keyIdx4 es₁ r4_2) with ⟨a2, b2, p2, q2c, u2⟩
            rw [hsl_1, hsl_2] at hc_eo2_rest
            dsimp only [] at hc_eo2_rest
            simp only [Bool.and_eq_true, Nat.ble_eq] at hc_eo2_rest
            rcases hc_eo2_rest with ⟨⟨⟨⟨⟨hsub_m, hw_sl⟩, hw_cst⟩, ht_p⟩, ht_q⟩, ht_r⟩
            have hr1_2_byte : Nat.testBit rk2Mask (keyIdx4 es (eh % 4)) = true := by
              rw [testBit_byte _ _ _ heo_lt]; exact hr1_2
            have hr1_ok_byte := mask_subset_testBit hsub_m hr1_2_byte
            rw [testBit_byte _ _ _ heo_lt] at hr1_ok_byte
            have hw1_eq : w1 = a1 * (d_m + 1) + b1 := by dsimp [w1, W, WpolyVal]; rw [hsl_1]
            have hw2_eq : W (keyIdx4 es₁ r4_2) (w1 + 1) = a2 * (w1 + 1) + b2 := by dsimp [W, WpolyVal]; rw [hsl_2]
            have hwk_eq : W (keyIdx4 s r4) (d_m + 2) = ak * (d_m + 2) + bk := by dsimp [W, WpolyVal]; rw [hsl_k]
            have hw_dom : W (keyIdx4 es₁ r4_2) (w1 + 1) ≤ W (keyIdx4 s r4) (d_m + 2) := by
              rw [hw2_eq, hw1_eq, hwk_eq]
              have h_wd := Nat.mul_le_mul_right d_m hw_sl
              have h_wl : a2 * (a1 * (d_m + 1) + b1 + 1) + b2 = (a2 * a1) * d_m + (a2 * (a1 + b1 + 1) + b2) := by ring
              have h_wr : ak * (d_m + 2) + bk = ak * d_m + (2 * ak + bk) := by ring
              omega
            have ht1_eq : T (keyIdx4 ns r4Sub) (d_m + 1) = p1 * (d_m + 1) * (d_m + 1) + q1 * (d_m + 1) + u1 := by
              dsimp [T, TpolyVal]; rw [hsl_1]
            have ht2_eq : T (keyIdx4 es₁ r4_2) (w1 + 1) = p2 * (w1 + 1) * (w1 + 1) + q2c * (w1 + 1) + u2 := by
              dsimp [T, TpolyVal]; rw [hsl_2]
            have htk_eq : T (keyIdx4 s r4) (d_m + 2) = pk * (d_m + 2) * (d_m + 2) + qk * (d_m + 2) + uk := by
              dsimp [T, TpolyVal]; rw [hsl_k]
            have ht_dom : 1 + k₁ + k₂ ≤ T (keyIdx4 s r4) (d_m + 2) := by
              rw [ht1_eq] at ht_1; rw [ht2_eq, hw1_eq] at ht_2; rw [htk_eq]
              have h_d2 := Nat.mul_le_mul_right (d_m * d_m) ht_p
              have h_d1 := Nat.mul_le_mul_right d_m ht_q
              have h_tl : 1 + (p1 * (d_m + 1) * (d_m + 1) + q1 * (d_m + 1) + u1) +
                  (p2 * (a1 * (d_m + 1) + b1 + 1) * (a1 * (d_m + 1) + b1 + 1) + q2c * (a1 * (d_m + 1) + b1 + 1) + u2) =
                  (p1 + p2 * a1 * a1) * (d_m * d_m) + (2 * p1 + q1 + 2 * p2 * a1 * (a1 + b1 + 1) + q2c * a1) * d_m +
                  (1 + (p1 + q1 + u1) + (p2 * (a1 + b1 + 1) * (a1 + b1 + 1) + q2c * (a1 + b1 + 1) + u2)) := by ring
              have h_tr : pk * (d_m + 2) * (d_m + 2) + qk * (d_m + 2) + uk =
                  pk * (d_m * d_m) + (4 * pk + qk) * d_m + (4 * pk + 2 * qk + uk) := by ring
              omega
            exact ⟨hr1_ok_byte, lt_of_lt_of_le hw_2 (Nat.pow_le_pow_right (by decide) hw_dom), ht_dom⟩
      · simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc1 hinv
        rcases hc1 with ⟨⟨hr1_out, hak⟩, hpqu⟩
        rcases hinv with ⟨rfl, rfl, rfl⟩
        have bw : w.toNat ≤ 1 := by cases w <;> decide
        have heh_mod : (2 * (2 * q + Nat.shiftRight r4 1) + w.toNat) % 4 =
            2 * Nat.shiftRight r4 1 + w.toNat := by rw [shiftRight_1]; omega
        have heh_div : (2 * (2 * q + Nat.shiftRight r4 1) + w.toNat) / 4 = q := by rw [shiftRight_1]; omega
        rw [heh_mod, heh_div]
        have heo_out_lt : keyIdx4 es (2 * Nat.shiftRight r4 1 + w.toNat) < 8 := by
          apply keyIdx4_lt; rw [shiftRight_1]; omega
        rw [testBit_byte _ _ _ heo_out_lt] at hr1_out
        have hw_le : m ≤ W (keyIdx4 s r4) m := by
          dsimp [W, WpolyVal]; rw [hsl_k]; dsimp only []
          have := Nat.le_mul_of_pos_left m hak; omega
        have ht_le : 1 ≤ T (keyIdx4 s r4) m := by
          dsimp [T, TpolyVal]; rw [hsl_k]; dsimp only []
          have := Nat.le_mul_of_pos_right pk hm1
          have := Nat.le_mul_of_pos_right (pk * m) hm1
          have := Nat.le_mul_of_pos_right qk hm1
          omega
        exact ⟨hr1_out, lt_of_lt_of_le hqm (Nat.pow_le_pow_right (by decide) hw_le), ht_le⟩

lemma checkPoly_sound {rule cert n input k : ℕ}
    (hchk : checkPoly rule cert = true)
    (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ (if n < 5 then 2 * (n + 2) ^ 2 - 1 else 2 ^ (n + 2) - 3) := by
  obtain ⟨es, eh, hsub⟩ := runs_none_to_subRun hrun
  have hinv := checkPoly_inv hchk
  unfold checkPoly at hchk
  dsimp only [] at hchk hinv
  set halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
  set act0 := Nat.land (Nat.shiftRight cert 10) 0xff
  set act1 := Nat.land (Nat.shiftRight cert 18) 0xff
  set r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
  set sl := unpackPolyAll cert
  set ev0 := buildArr8 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 20 rule (Nat.ble 4 k) (Nat.land k 3)
    else none
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨h_a0f, h_a1f⟩, _⟩, _⟩, h_b1⟩, h_b2⟩
  rw [allRange_iff] at h_b1 h_b2
  by_cases hn1 : n = 1
  · subst hn1
    have hinp2 : input < 2 := by simpa using hinp
    have hact0_i : Nat.testBit act0 (keyIdx4 false input) = true := by
      rw [keyIdx4_false]; exact low4_all_true h_a0f (by omega)
    obtain ⟨hh0, hev⟩ := (hinv k 0 false 0 input (by omega) (by decide) es eh (by simpa using hsub)).1 rfl hact0_i
    rw [keyIdx4_false] at hh0 hact0_i
    have hb1 := h_b1 input hinp2
    rw [hh0] at hb1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb1
    have hev_g : ev0.get input = some (k, es, eh) := by
      rw [buildArr8_get _ (by omega : input < 8)]
      have hb4 : Nat.ble 4 input = false := by interval_cases input <;> decide
      have hl3 : Nat.land input 3 = input := by interval_cases input <;> decide
      simp [hact0_i, hh0, hb4, hl3, hev]
    rw [hev_g] at hb1
    simp only [Nat.ble_eq] at hb1
    norm_num; omega
  · by_cases hn2 : n = 2
    · subst hn2
      have hinp4 : input < 4 := by simpa using hinp
      have hact0_i : Nat.testBit act0 (keyIdx4 false input) = true := by
        rw [keyIdx4_false]; exact low4_all_true h_a0f hinp4
      obtain ⟨hh0, hev⟩ := (hinv k 0 false 0 input hinp4 (by decide) es eh (by simpa using hsub)).1 rfl hact0_i
      rw [keyIdx4_false] at hh0 hact0_i
      have hb2_pair := h_b2 input hinp4
      simp only [Bool.and_eq_true] at hb2_pair
      have hb2_0 := hb2_pair.1
      rw [hh0] at hb2_0
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb2_0
      have hev_g : ev0.get input = some (k, es, eh) := by
        rw [buildArr8_get _ (by omega : input < 8)]
        have hb4 : Nat.ble 4 input = false := by interval_cases input <;> decide
        have hl3 : Nat.land input 3 = input := by interval_cases input <;> decide
        simp [hact0_i, hh0, hb4, hl3, hev]
      rw [hev_g] at hb2_0
      simp only [Nat.ble_eq] at hb2_0
      norm_num; omega
    · have hn3 : 3 ≤ n := by omega
      set m := n - 2
      have hm1 : 1 ≤ m := by omega
      have hq_lt : input / 4 < 2 ^ m := by
        have hpow : 2 ^ n = 4 * 2 ^ m := by rw [show n = m + 2 by omega, pow_add]; ring
        omega
      have hr4_lt : input % 4 < 4 := by omega
      have hinp_eq : 4 * (input / 4) + input % 4 = input := by omega
      rw [← hinp_eq] at hsub
      have hact1_i : Nat.testBit act1 (keyIdx4 false (input % 4)) = true := by
        rw [keyIdx4_false]; exact low4_all_true h_a1f hr4_lt
      obtain ⟨hr1_ok, _, ht_ok⟩ := (hinv k m false (input / 4) (input % 4) hr4_lt hq_lt es eh hsub).2 hm1 hact1_i
      rw [keyIdx4_false] at hr1_ok ht_ok
      have hb2_pair := h_b2 (input % 4) hr4_lt
      simp only [Bool.and_eq_true] at hb2_pair
      have hb2_r1 := hb2_pair.2
      set r4 := input % 4
      set rkMask := Nat.land (Nat.shiftRight r1 (8 * r4)) 0xff
      cases hzf : Nat.beq rkMask 0 with
      | true =>
        have hfalse := mask_zero_testBit_false (eo := keyIdx4 es (eh % 4)) hzf
        rw [testBit_byte _ _ _ (keyIdx4_lt (by omega)), hr1_ok] at hfalse; cases hfalse
      | false =>
        rw [hzf] at hb2_r1
        simp only [Bool.false_eq_true, ↓reduceIte] at hb2_r1
        rcases hsl_r : sl.get r4 with ⟨ar, br, pr, qr, ur⟩
        unfold TpolyVal at ht_ok
        rw [hsl_r] at hb2_r1 ht_ok
        dsimp only [] at ht_ok
        simp only [Bool.and_eq_true, Nat.ble_eq] at hb2_r1
        rcases hb2_r1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht1, ht2⟩, hp⟩, hq⟩, hu⟩, ht3⟩, ht4⟩, ht5⟩, ht6⟩, ht7⟩
        by_cases hnlt5 : n < 5
        · simp only [hnlt5, ↓reduceIte]
          have : n = 3 ∨ n = 4 := by omega
          rcases this with rfl | rfl
          · have hm_eq : m = 1 := rfl; rw [hm_eq] at ht_ok; norm_num; omega
          · have hm_eq : m = 2 := rfl; rw [hm_eq] at ht_ok; norm_num; omega
        · simp only [hnlt5, ↓reduceIte]
          have hm3 : 3 ≤ m := by omega
          have hexp := poly_le_exp_bound hp hq hu ht3 ht4 ht5 ht6 ht7 hm3
          have hm4 : m + 4 = n + 2 := by omega
          rw [hm4] at hexp
          omega

-- Now Soundness of checkExp!
def TexpVal (sl : Arr8 (ℕ × ℕ × ℕ × ℕ)) (k m : ℕ) : ℕ :=
  let (t1, t2, c, bb) := sl.get k
  if m = 1 then t1
  else if m = 2 then t2
  else c * 2 ^ (m - 3) + bb - 64

lemma checkExp_inv {rule cert : ℕ} (hchk : checkExp rule cert = true) :
    let halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
    let act0 := Nat.land (Nat.shiftRight cert 10) 0xff
    let act1 := Nat.land (Nat.shiftRight cert 18) 0xff
    let r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
    let sl := unpackExpAll cert
    ∀ kSteps : ℕ, ∀ m : ℕ, ∀ s : Bool, ∀ q r4 : ℕ, r4 < 4 → q < 2 ^ m →
      ∀ es : Bool, ∀ eh : ℕ, SubRun rule s (4 * q + r4) kSteps es eh →
        (m = 0 → Nat.testBit act0 (keyIdx4 s r4) = true →
          Nat.testBit halt0 (keyIdx4 s r4) = true ∧
          evalSubFuel 20 rule s r4 = some (kSteps, es, eh)) ∧
        (1 ≤ m → Nat.testBit act1 (keyIdx4 s r4) = true →
          Nat.testBit r1 (8 * keyIdx4 s r4 + keyIdx4 es (eh % 4)) = true ∧
          eh / 4 < 2 ^ m ∧
          kSteps ≤ TexpVal sl (keyIdx4 s r4) m) := by
  unfold checkExp at hchk
  dsimp only [] at hchk ⊢
  set halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
  set act0 := Nat.land (Nat.shiftRight cert 10) 0xff
  set act1 := Nat.land (Nat.shiftRight cert 18) 0xff
  set r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
  set sl := unpackExpAll cert
  set ev0 := buildArr8 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 20 rule (Nat.ble 4 k) (Nat.land k 3)
    else none
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, h_act0⟩, h_act1⟩, _⟩, _⟩
  rw [allRange_iff] at h_act1
  -- Helper: any active key with a true bit in r1 has 65 <= ck + bbk
  have h_pos_slot : ∀ k < 8, Nat.testBit act1 k = true →
      ∀ eo < 8, Nat.testBit r1 (8 * k + eo) = true →
        let (t1k, t2k, ck, bbk) := sl.get k
        1 ≤ t1k ∧ 1 ≤ t2k ∧ 65 ≤ ck + bbk := by
    intro k hk ha eo heo hr1_bit
    have hc := h_act1 k hk
    rw [ha] at hc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hsl : sl.get k with ⟨t1k, t2k, ck, bbk⟩
    rw [hsl] at hc
    simp only [Bool.and_eq_true] at hc
    have h_guard := hc.1
    set rkMask := Nat.land (Nat.shiftRight r1 (8 * k)) 0xff
    have hnz : Nat.beq rkMask 0 = false := by
      cases hb : Nat.beq rkMask 0
      · rfl
      · have hz := mask_zero_testBit_false (eo := eo) hb
        rw [testBit_byte _ _ _ heo, hr1_bit] at hz; cases hz
    rw [hnz] at h_guard
    simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h_guard
    exact ⟨h_guard.1.1, h_guard.1.2, h_guard.2⟩
  intro kSteps
  induction kSteps using Nat.strong_induction_on with
  | h kSteps ih =>
    intro m s q r4 hr4 hqm es eh hsub
    have hk_lt : keyIdx4 s r4 < 8 := keyIdx4_lt hr4
    have hk_s : Nat.ble 4 (keyIdx4 s r4) = s := keyIdx4_s hr4
    have hk_r4 : Nat.land (keyIdx4 s r4) 3 = r4 := keyIdx4_r4 hr4
    have heo_lt : keyIdx4 es (eh % 4) < 8 := keyIdx4_lt (by omega)
    constructor
    · intro hm0 hact0_k
      subst hm0
      have hq0 : q = 0 := by simpa using hqm
      subst hq0
      exact act0_inv_step rfl h_act0 hr4 (by simpa using hsub) hact0_k
        (fun k' hk' ns r4' hr4' es' eh' hs' ha' =>
          (ih k' hk' 0 ns 0 r4' hr4' (by decide) es' eh' (by simpa using hs')).1 rfl ha')
        (fun k' hk' m' hm' ns q' r4' hr4' hq' es' eh' hs' ha' =>
          ((ih k' hk' m' ns q' r4' hr4' hq' es' eh' hs').2 hm' ha').1)
    · intro hm1 hact1_k
      have hc1 := h_act1 (keyIdx4 s r4) hk_lt
      rw [hact1_k] at hc1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk_s, hk_r4] at hc1
      rcases hsl_k : sl.get (keyIdx4 s r4) with ⟨t1k, t2k, ck, bbk⟩
      rw [hsl_k] at hc1
      simp only [Bool.and_eq_true] at hc1
      have hc1_body := hc1.2
      have hinv := subRun_invF hsub
      rw [h4_mod2, h4_div2 q r4] at hinv
      rcases hd : decodeStepFast rule s (Nat.testBit r4 0) with ⟨ns, w, isOut⟩
      rw [hd] at hc1_body hinv
      cases isOut
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc1_body hinv
        rcases hc1_body with ⟨hc1_m1, hc1_m2⟩
        rw [allRange_iff] at hc1_m1 hc1_m2
        obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
        have hk1_pos := subRun_pos hsub₁
        have hk2_pos := subRun_pos hsub₂
        by_cases hm_eq1 : m = 1
        · subst hm_eq1
          have hq_lt2 : q < 2 := by simpa using hqm
          have hc_bit := hc1_m1 q hq_lt2
          simp only [Bool.and_eq_true] at hc_bit
          rcases hc_bit with ⟨hact0_k1, hc_bit_rest⟩
          set r4Sub := 2 * q + Nat.shiftRight r4 1
          have hr4Sub_lt : r4Sub < 4 := by dsimp only [r4Sub]; rw [shiftRight_1]; omega
          obtain ⟨hhalt_k1, hev_k1⟩ := (ih k₁ (by omega) 0 ns 0 r4Sub hr4Sub_lt (by decide) es₁ eh₁ (by simpa using hsub₁)).1 rfl hact0_k1
          rw [hhalt_k1] at hc_bit_rest
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_bit_rest
          have hev_k1_get : ev0.get (keyIdx4 ns r4Sub) = some (k₁, es₁, eh₁) := by
            have hlt1 : keyIdx4 ns r4Sub < 8 := keyIdx4_lt hr4Sub_lt
            rw [buildArr8_get _ hlt1]
            simp [hact0_k1, hhalt_k1, keyIdx4_s hr4Sub_lt, keyIdx4_r4 hr4Sub_lt, hev_k1]
          rw [hev_k1_get] at hc_bit_rest
          dsimp only [] at hc_bit_rest
          obtain ⟨hdecomp2, hr4_2_lt⟩ := eh1_step_decomp eh₁ w
          set q2 := 2 * Nat.shiftRight eh₁ 2 + Nat.land (Nat.shiftRight eh₁ 1) 1
          set r4_2 := 2 * Nat.land eh₁ 1 + w.toNat
          rw [hdecomp2] at hsub₂
          have htexp1 : TexpVal sl (keyIdx4 s r4) 1 = t1k := by unfold TexpVal; rw [hsl_k]; rfl
          rw [htexp1]
          by_cases hq2 : q2 = 0
          · have hbq2 : Nat.beq q2 0 = true := beq_eq_decide q2 0 ▸ decide_eq_true hq2
            rw [hbq2] at hc_bit_rest
            simp only [↓reduceIte, Bool.and_eq_true] at hc_bit_rest
            rw [hq2] at hsub₂
            obtain ⟨hhalt_k2, hev_k2⟩ := (ih k₂ (by omega) 0 es₁ 0 r4_2 hr4_2_lt (by decide) es eh (by simpa using hsub₂)).1 rfl hc_bit_rest.1
            have hc2_rest := hc_bit_rest.2
            rw [hhalt_k2] at hc2_rest
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2_rest
            have hev_k2_get : ev0.get (keyIdx4 es₁ r4_2) = some (k₂, es, eh) := by
              have hlt2 : keyIdx4 es₁ r4_2 < 8 := keyIdx4_lt hr4_2_lt
              rw [buildArr8_get _ hlt2]
              simp [hc_bit_rest.1, hhalt_k2, keyIdx4_s hr4_2_lt, keyIdx4_r4 hr4_2_lt, hev_k2]
            rw [hev_k2_get] at hc2_rest
            simp only [Bool.and_eq_true, Nat.ble_eq, shiftRight_2, land_eq_mod_4] at hc2_rest
            rcases hc2_rest with ⟨⟨hr1_ok, hw_ok⟩, ht_ok⟩
            rw [testBit_byte _ _ _ heo_lt] at hr1_ok
            exact ⟨hr1_ok, by omega, ht_ok⟩
          · have hbq2 : Nat.beq q2 0 = false := by rw [beq_eq_decide]; exact decide_eq_false hq2
            rw [hbq2] at hc_bit_rest
            rcases hsl_2 : sl.get (keyIdx4 es₁ r4_2) with ⟨t1_2, t2_2, c2, bb2⟩
            simp only [Bool.false_eq_true, ↓reduceIte, hsl_2, Bool.and_eq_true, Nat.ble_eq, shiftLeft_1] at hc_bit_rest
            rcases hc_bit_rest with ⟨⟨hq2_lt, hact1_k2⟩, hc2_mask⟩
            set m2 := bitlen (Nat.shiftRight eh₁ 2) + 1
            obtain ⟨hr1_2, hw_2, ht_2⟩ := (ih k₂ (by omega) m2 es₁ q2 r4_2 hr4_2_lt (by omega) es eh hsub₂).2 (by omega) hact1_k2
            set rk2Mask := Nat.land (Nat.shiftRight r1 (8 * keyIdx4 es₁ r4_2)) 0xff
            cases hz2 : Nat.beq rk2Mask 0 with
            | true =>
              have hfalse := mask_zero_testBit_false (eo := keyIdx4 es (eh % 4)) hz2
              rw [testBit_byte _ _ _ heo_lt, hr1_2] at hfalse; cases hfalse
            | false =>
              rw [hz2] at hc2_mask
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc2_mask
              rcases hc2_mask with ⟨⟨hsub_m, hm2_le1⟩, ht_le⟩
              have hm2_eq1 : m2 = 1 := by omega
              rw [hm2_eq1] at hw_2 ht_2
              have htexp2 : TexpVal sl (keyIdx4 es₁ r4_2) 1 = t1_2 := by unfold TexpVal; rw [hsl_2]; rfl
              rw [htexp2] at ht_2
              have hr1_2_byte : Nat.testBit rk2Mask (keyIdx4 es (eh % 4)) = true := by
                rw [testBit_byte _ _ _ heo_lt]; exact hr1_2
              have hr1_ok_byte := mask_subset_testBit hsub_m hr1_2_byte
              rw [testBit_byte _ _ _ heo_lt] at hr1_ok_byte
              exact ⟨hr1_ok_byte, hw_2, by omega⟩
        · obtain ⟨d_m, rfl⟩ : ∃ d_m, m = d_m + 2 := ⟨m - 2, by omega⟩
          have hq_div_lt : q / 2 < 2 ^ (d_m + 1) := by
            rw [show d_m + 2 = (d_m + 1) + 1 by omega, Nat.pow_succ] at hqm; omega
          have hq_mod_lt : q % 2 < 2 := by omega
          set r4Sub := 2 * (q % 2) + Nat.shiftRight r4 1
          have hr4Sub_lt : r4Sub < 4 := by dsimp only [r4Sub]; rw [shiftRight_1]; omega
          have h1_eq : 2 * q + Nat.shiftRight r4 1 = 4 * (q / 2) + r4Sub := by dsimp only [r4Sub]; omega
          rw [h1_eq] at hsub₁
          have hc_bit := hc1_m2 (q % 2) hq_mod_lt
          rcases hsl_1 : sl.get (keyIdx4 ns r4Sub) with ⟨t1_1, t2_1, c1, bb1⟩
          rw [hsl_1] at hc_bit
          simp only [Bool.and_eq_true] at hc_bit
          rcases hc_bit with ⟨hact1_k1, hc_eo1_all⟩
          rw [allRange_iff] at hc_eo1_all
          obtain ⟨hr1_1, hw_1, ht_1⟩ := (ih k₁ (by omega) (d_m + 1) ns (q / 2) r4Sub hr4Sub_lt hq_div_lt es₁ eh₁ hsub₁).2 (by omega) hact1_k1
          set eo1 := keyIdx4 es₁ (eh₁ % 4)
          have heo1_lt : eo1 < 8 := keyIdx4_lt (by omega)
          have hc_eo1 := hc_eo1_all eo1 heo1_lt
          have hrk1_true : Nat.testBit (Nat.land (Nat.shiftRight r1 (8 * keyIdx4 ns r4Sub)) 0xff) eo1 = true := by
            rw [testBit_byte _ _ _ heo1_lt]; exact hr1_1
          rw [hrk1_true] at hc_eo1
          dsimp only [eo1] at hc_eo1
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            keyIdx4_s (by omega : eh₁ % 4 < 4), keyIdx4_r4 (by omega : eh₁ % 4 < 4)] at hc_eo1
          obtain ⟨hdecomp2, hr4_2_lt⟩ := eh1_step_decomp eh₁ w
          set q2 := 2 * Nat.shiftRight eh₁ 2 + Nat.land (Nat.shiftRight eh₁ 1) 1
          have hr4_2_eq : 2 * Nat.land (eh₁ % 4) 1 + w.toNat = 2 * Nat.land eh₁ 1 + w.toNat := by
            rw [land_eq_mod_2, land_eq_mod_2]; omega
          rw [hr4_2_eq] at hc_eo1
          set r4_2 := 2 * Nat.land eh₁ 1 + w.toNat
          rcases hsl_2 : sl.get (keyIdx4 es₁ r4_2) with ⟨t1_2, t2_2, c2, bb2⟩
          rw [hsl_2] at hc_eo1
          simp only [Bool.and_eq_true] at hc_eo1
          rcases hc_eo1 with ⟨hact1_k2, hc_eo2_rest⟩
          rw [hdecomp2] at hsub₂
          have hq2_lt : q2 < 2 ^ (d_m + 2) := by
            dsimp only [q2]; rw [shiftRight_2, shiftRight_1, land_eq_mod_2, show d_m + 2 = (d_m + 1) + 1 by omega, Nat.pow_succ]; omega
          obtain ⟨hr1_2, hw_2, ht_2⟩ := (ih k₂ (by omega) (d_m + 2) es₁ q2 r4_2 hr4_2_lt hq2_lt es eh hsub₂).2 (by omega) hact1_k2
          set rk2Mask := Nat.land (Nat.shiftRight r1 (8 * keyIdx4 es₁ r4_2)) 0xff
          cases hz2 : Nat.beq rk2Mask 0 with
          | true =>
            have hfalse := mask_zero_testBit_false (eo := keyIdx4 es (eh % 4)) hz2
            rw [testBit_byte _ _ _ heo_lt, hr1_2] at hfalse; cases hfalse
          | false =>
            rw [hz2] at hc_eo2_rest
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc_eo2_rest
            rcases hc_eo2_rest with ⟨⟨⟨⟨hsub_m, hm2_chk⟩, hm3_chk⟩, hsl_chk⟩, hx1_chk⟩
            have hr1_2_byte : Nat.testBit rk2Mask (keyIdx4 es (eh % 4)) = true := by
              rw [testBit_byte _ _ _ heo_lt]; exact hr1_2
            have hr1_ok_byte := mask_subset_testBit hsub_m hr1_2_byte
            rw [testBit_byte _ _ _ heo_lt] at hr1_ok_byte
            -- Get 65 <= c + bb for k1, k2, k
            have hp1 := h_pos_slot (keyIdx4 ns r4Sub) (keyIdx4_lt hr4Sub_lt) hact1_k1 eo1 heo1_lt hr1_1
            rw [hsl_1] at hp1
            have hp2 := h_pos_slot (keyIdx4 es₁ r4_2) (keyIdx4_lt hr4_2_lt) hact1_k2 (keyIdx4 es (eh % 4)) heo_lt hr1_2
            rw [hsl_2] at hp2
            have hpk := h_pos_slot (keyIdx4 s r4) hk_lt hact1_k (keyIdx4 es (eh % 4)) heo_lt hr1_ok_byte
            rw [hsl_k] at hpk
            refine ⟨hr1_ok_byte, hw_2, ?_⟩
            rcases d_m with _ | _ | d_ge2
            · -- d_m = 0 => m = 2
              unfold TexpVal at ht_1 ht_2 ⊢
              rw [hsl_1] at ht_1; rw [hsl_2] at ht_2; rw [hsl_k]
              simp only [ ↓reduceIte, show ¬(2 = 1) by decide] at ht_1 ht_2 ⊢
              omega
            · -- d_m = 1 => m = 3
              unfold TexpVal at ht_1 ht_2 ⊢
              rw [hsl_1] at ht_1; rw [hsl_2] at ht_2; rw [hsl_k]
              simp only [↓reduceIte, show ¬(2 = 1) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide,
                show 3 - 3 = 0 by rfl, pow_zero, mul_one] at ht_1 ht_2 ⊢
              omega
            · -- d_m = d_ge2 + 2 => m = d_ge2 + 4 >= 4
              unfold TexpVal at ht_1 ht_2 ⊢
              rw [hsl_1] at ht_1; rw [hsl_2] at ht_2; rw [hsl_k]
              simp only [show ¬(d_ge2 + 3 = 1) by omega, show ¬(d_ge2 + 3 = 2) by omega,
                show ¬(d_ge2 + 4 = 1) by omega, show ¬(d_ge2 + 4 = 2) by omega, ↓reduceIte,
                show d_ge2 + 3 - 3 = d_ge2 by omega, show d_ge2 + 4 - 3 = d_ge2 + 1 by omega] at ht_1 ht_2 ⊢
              set X := 2 ^ d_ge2
              have hX1 : 1 ≤ X := Nat.one_le_pow d_ge2 2 (by decide)
              have hpow_succ : 2 ^ (d_ge2 + 1) = 2 * X := by dsimp [X]; rw [Nat.pow_succ]; ring
              rw [hpow_succ] at ht_2 ⊢
              have hmul : (c1 + 2 * c2) * (X - 1) ≤ (2 * ck) * (X - 1) := Nat.mul_le_mul_right _ hsl_chk
              have hmul2 : c1 * X + 2 * (c2 * X) + 2 * ck ≤ 2 * (ck * X) + c1 + 2 * c2 := by
                have hX_sub : X - 1 + 1 = X := by omega
                have h1 : (c1 + 2 * c2) * X = (c1 + 2 * c2) * (X - 1) + (c1 + 2 * c2) := by
                  conv_lhs => rw [← hX_sub]
                  ring
                have h2 : (2 * ck) * X = (2 * ck) * (X - 1) + 2 * ck := by
                  conv_lhs => rw [← hX_sub]
                  ring
                have h3 : c1 * X + 2 * (c2 * X) = (c1 + 2 * c2) * X := by ring
                have h4 : 2 * (ck * X) = (2 * ck) * X := by ring
                omega
              have h_c2x : c2 * (2 * X) = 2 * (c2 * X) := by ring
              have h_ckx : ck * (2 * X) = 2 * (ck * X) := by ring
              omega
      · simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc1_body hinv
        rcases hc1_body with ⟨⟨⟨hr1_out, ht1_ge⟩, ht2_ge⟩, hcb_ge⟩
        rcases hinv with ⟨rfl, rfl, rfl⟩
        have bw : w.toNat ≤ 1 := by cases w <;> decide
        have heh_mod : (2 * (2 * q + Nat.shiftRight r4 1) + w.toNat) % 4 =
            2 * Nat.shiftRight r4 1 + w.toNat := by rw [shiftRight_1]; omega
        have heh_div : (2 * (2 * q + Nat.shiftRight r4 1) + w.toNat) / 4 = q := by rw [shiftRight_1]; omega
        rw [heh_mod, heh_div]
        have heo_out_lt : keyIdx4 es (2 * Nat.shiftRight r4 1 + w.toNat) < 8 := by
          apply keyIdx4_lt; rw [shiftRight_1]; omega
        rw [testBit_byte _ _ _ heo_out_lt] at hr1_out
        refine ⟨hr1_out, hqm, ?_⟩
        unfold TexpVal; rw [hsl_k]
        by_cases hm_1 : m = 1
        · simp [hm_1, ht1_ge]
        · by_cases hm_2 : m = 2
          · simp [hm_2, ht2_ge]
          · simp only [hm_1, hm_2, ↓reduceIte]
            have hX : 1 ≤ 2 ^ (m - 3) := Nat.one_le_pow _ 2 (by decide)
            have hck_le : ck ≤ ck * 2 ^ (m - 3) := Nat.le_mul_of_pos_right ck hX
            omega

lemma checkExp_sound {rule cert n input k : ℕ}
    (hchk : checkExp rule cert = true)
    (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ (if n < 5 then 2 * (n + 2) ^ 2 - 1 else 2 ^ (n + 2) - 3) := by
  obtain ⟨es, eh, hsub⟩ := runs_none_to_subRun hrun
  have hinv := checkExp_inv hchk
  unfold checkExp at hchk
  dsimp only [] at hchk hinv
  set halt0 := Nat.land (Nat.shiftRight cert 2) 0xff
  set act0 := Nat.land (Nat.shiftRight cert 10) 0xff
  set act1 := Nat.land (Nat.shiftRight cert 18) 0xff
  set r1 := Nat.land (Nat.shiftRight cert 26) 0xffffffffffffffff
  set sl := unpackExpAll cert
  set ev0 := buildArr8 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 20 rule (Nat.ble 4 k) (Nat.land k 3)
    else none
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨h_a0f, h_a1f⟩, _⟩, h_act1⟩, h_b1⟩, h_b2⟩
  rw [allRange_iff] at h_act1 h_b1 h_b2
  by_cases hn1 : n = 1
  · subst hn1
    have hinp2 : input < 2 := by simpa using hinp
    have hact0_i : Nat.testBit act0 (keyIdx4 false input) = true := by
      rw [keyIdx4_false]; exact low4_all_true h_a0f (by omega)
    obtain ⟨hh0, hev⟩ := (hinv k 0 false 0 input (by omega) (by decide) es eh (by simpa using hsub)).1 rfl hact0_i
    rw [keyIdx4_false] at hh0 hact0_i
    have hb1 := h_b1 input hinp2
    rw [hh0] at hb1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb1
    have hev_g : ev0.get input = some (k, es, eh) := by
      rw [buildArr8_get _ (by omega : input < 8)]
      have hb4 : Nat.ble 4 input = false := by interval_cases input <;> decide
      have hl3 : Nat.land input 3 = input := by interval_cases input <;> decide
      simp [hact0_i, hh0, hb4, hl3, hev]
    rw [hev_g] at hb1
    simp only [Nat.ble_eq] at hb1
    norm_num; omega
  · by_cases hn2 : n = 2
    · subst hn2
      have hinp4 : input < 4 := by simpa using hinp
      have hact0_i : Nat.testBit act0 (keyIdx4 false input) = true := by
        rw [keyIdx4_false]; exact low4_all_true h_a0f hinp4
      obtain ⟨hh0, hev⟩ := (hinv k 0 false 0 input hinp4 (by decide) es eh (by simpa using hsub)).1 rfl hact0_i
      rw [keyIdx4_false] at hh0 hact0_i
      have hb2_pair := h_b2 input hinp4
      simp only [Bool.and_eq_true] at hb2_pair
      have hb2_0 := hb2_pair.1
      rw [hh0] at hb2_0
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb2_0
      have hev_g : ev0.get input = some (k, es, eh) := by
        rw [buildArr8_get _ (by omega : input < 8)]
        have hb4 : Nat.ble 4 input = false := by interval_cases input <;> decide
        have hl3 : Nat.land input 3 = input := by interval_cases input <;> decide
        simp [hact0_i, hh0, hb4, hl3, hev]
      rw [hev_g] at hb2_0
      simp only [Nat.ble_eq] at hb2_0
      norm_num; omega
    · have hn3 : 3 ≤ n := by omega
      set m := n - 2
      have hm1 : 1 ≤ m := by omega
      have hq_lt : input / 4 < 2 ^ m := by
        have hpow : 2 ^ n = 4 * 2 ^ m := by rw [show n = m + 2 by omega, pow_add]; ring
        omega
      have hr4_lt : input % 4 < 4 := by omega
      have hinp_eq : 4 * (input / 4) + input % 4 = input := by omega
      rw [← hinp_eq] at hsub
      have hact1_i : Nat.testBit act1 (keyIdx4 false (input % 4)) = true := by
        rw [keyIdx4_false]; exact low4_all_true h_a1f hr4_lt
      obtain ⟨hr1_ok, _, ht_ok⟩ := (hinv k m false (input / 4) (input % 4) hr4_lt hq_lt es eh hsub).2 hm1 hact1_i
      rw [keyIdx4_false] at hr1_ok ht_ok hact1_i
      have hb2_pair := h_b2 (input % 4) hr4_lt
      simp only [Bool.and_eq_true] at hb2_pair
      have hb2_r1 := hb2_pair.2
      set r4 := input % 4
      set rkMask := Nat.land (Nat.shiftRight r1 (8 * r4)) 0xff
      cases hzf : Nat.beq rkMask 0 with
      | true =>
        have hfalse := mask_zero_testBit_false (eo := keyIdx4 es (eh % 4)) hzf
        rw [testBit_byte _ _ _ (keyIdx4_lt (by omega)), hr1_ok] at hfalse; cases hfalse
      | false =>
        rw [hzf] at hb2_r1
        simp only [Bool.false_eq_true, ↓reduceIte] at hb2_r1
        rcases hsl_r : sl.get r4 with ⟨t1r, t2r, cr, bbr⟩
        rw [hsl_r] at hb2_r1
        simp only [Bool.and_eq_true, Nat.ble_eq] at hb2_r1
        rcases hb2_r1 with ⟨⟨⟨ht1, ht2⟩, hcr⟩, hcbb⟩
        unfold TexpVal at ht_ok
        rw [hsl_r] at ht_ok
        by_cases hnlt5 : n < 5
        · simp only [hnlt5, ↓reduceIte]
          have : n = 3 ∨ n = 4 := by omega
          rcases this with rfl | rfl
          · have hm_eq : m = 1 := rfl; rw [hm_eq] at ht_ok; simp at ht_ok; norm_num; omega
          · have hm_eq : m = 2 := rfl; rw [hm_eq] at ht_ok; simp at ht_ok; norm_num; omega
        · simp only [hnlt5, ↓reduceIte]
          have hm3 : 3 ≤ m := by omega
          simp only [show ¬(m = 1) by omega, show ¬(m = 2) by omega, ↓reduceIte] at ht_ok
          have hc_r4 := h_act1 r4 (by omega)
          dsimp only [rkMask] at hzf
          rw [hact1_i, hsl_r, hzf] at hc_r4
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_false, Nat.ble_eq] at hc_r4
          have hpos_cb : 65 ≤ cr + bbr := hc_r4.1.2
          set X := 2 ^ (m - 3)
          have hX1 : 1 ≤ X := Nat.one_le_pow _ 2 (by decide)
          have hpow_n : 2 ^ (n + 2) = 128 * X := by
            dsimp [X]; rw [show n + 2 = 7 + (m - 3) by omega, pow_add]; norm_num
          rw [hpow_n]
          have hmul : cr * (X - 1) ≤ 128 * (X - 1) := Nat.mul_le_mul_right _ hcr
          have hX_sub : X - 1 + 1 = X := by omega
          have h1 : cr * X = cr * (X - 1) + cr := by
            conv_lhs => rw [← hX_sub]
            ring
          have h2 : 128 * X = 128 * (X - 1) + 128 := by
            conv_lhs => rw [← hX_sub]
            ring
          omega

inductive CTree where
  | l (v : ℕ)
  | n (left right : CTree)

def checkTreeWith (chk : ℕ → ℕ → Bool) : ℕ → ℕ → CTree → Bool
  | lo, 0, .l v => chk lo v
  | lo, d + 1, .n left right => checkTreeWith chk lo d left && checkTreeWith chk (lo + Nat.shiftLeft 1 d) d right
  | _, _, _ => false

lemma checkTreeWith_sound {chk : ℕ → ℕ → Bool} :
    ∀ d lo (t : CTree), checkTreeWith chk lo d t = true →
      ∀ rule, lo ≤ rule → rule < lo + 2 ^ d → ∃ v, chk rule v = true := by
  intro d
  induction d with
  | zero =>
    intro lo t ht rule hlo hhi
    cases t with
    | l v =>
      have hr : rule = lo := by omega
      subst hr; exact ⟨v, ht⟩
    | n _ _ => cases ht
  | succ d ih =>
    intro lo t ht rule hlo hhi
    cases t with
    | l _ => cases ht
    | n left right =>
      simp only [checkTreeWith, Bool.and_eq_true, shiftLeft_1] at ht
      by_cases hmid : rule < lo + 2 ^ d
      · exact ih lo left ht.1 rule hlo hmid
      · apply ih (lo + 2 ^ d) right ht.2 rule (by omega)
        rw [Nat.pow_succ] at hhi; omega

end V11SoundTest

namespace V11A393317
open OMA.S_oeis_a393317
open V11SoundTest
def decodeStep (rule : ℕ) (s : Bool) (b : ℕ) : Bool × Bool × Bool :=
  let index := (if s then 0 else 2) + b % 2
  let digit := rule / 8 ^ index % 8
  (decide (4 ≤ digit), decide (2 ≤ digit % 4), decide (digit % 2 = 1))

lemma step_eq_decode (rule : ℕ) (s : Bool) (L : List Bool) (h : ℕ) :
    step rule ⟨s, L, h⟩ =
      let (ns, w, isOut) := decodeStep rule s (h % 2)
      if isOut then outward ns (2 * (h / 2) + w.toNat) L
      else some ⟨ns, w :: L, h / 2⟩ := by
  unfold step decodeStep
  have hmod : (h % 2) % 2 = h % 2 := Nat.mod_mod h 2
  simp only [hmod]
  by_cases hd : (rule / 8 ^ ((if s then 0 else 2) + h % 2) % 8) % 2 = 1
  · simp [hd]
  · simp [- Bool.not_eq_true]

lemma subRun_out {rule : ℕ} {s : Bool} {h : ℕ} {ns w : Bool}
    (hd : decodeStep rule s (h % 2) = (ns, w, true)) :
    SubRun rule s h 1 ns (2 * (h / 2) + w.toNat) := by
  intro L
  have hs : step rule ⟨s, L, h⟩ = outward ns (2 * (h / 2) + w.toNat) L := by
    rw [step_eq_decode, hd]; rfl
  rw [← hs]
  exact Runs.one _

lemma subRun_in {rule : ℕ} {s : Bool} {h : ℕ} {ns w : Bool}
    {k₁ k₂ : ℕ} {es₁ es : Bool} {eh₁ eh : ℕ}
    (hd : decodeStep rule s (h % 2) = (ns, w, false))
    (h₁ : SubRun rule ns (h / 2) k₁ es₁ eh₁)
    (h₂ : SubRun rule es₁ (2 * eh₁ + w.toNat) k₂ es eh) :
    SubRun rule s h (1 + k₁ + k₂) es eh := by
  intro L
  have hs : step rule ⟨s, L, h⟩ = some ⟨ns, w :: L, h / 2⟩ := by
    rw [step_eq_decode, hd]; rfl
  have hr1 : Runs rule ⟨ns, w :: L, h / 2⟩ k₁ (some ⟨es₁, L, 2 * eh₁ + w.toNat⟩) := h₁ (w :: L)
  have hr2 : Runs rule ⟨es₁, L, 2 * eh₁ + w.toNat⟩ k₂ (outward es eh L) := h₂ L
  have h12 := runs_trans hr1 hr2
  have heq : 1 + k₁ + k₂ = (k₁ + k₂) + 1 := by omega
  rw [heq]
  exact Runs.more hs h12

lemma runs_none_decomp :
    ∀ k : ℕ, ∀ {rule : ℕ} {s : Bool} {L : List Bool} {h : ℕ},
      Runs rule ⟨s, L, h⟩ k none →
        ∃ k₁ es eh, SubRun rule s h k₁ es eh ∧
          ((L = [] ∧ k = k₁) ∨
           (∃ bit L', L = bit :: L' ∧ ∃ k₂, k = k₁ + k₂ ∧
             Runs rule ⟨es, L', 2 * eh + bit.toNat⟩ k₂ none)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro rule s L h hr
    rcases hd : decodeStep rule s (h % 2) with ⟨ns, w, isOut⟩
    cases isOut
    · have hs : step rule ⟨s, L, h⟩ = some ⟨ns, w :: L, h / 2⟩ := by
        rw [step_eq_decode, hd]; rfl
      obtain ⟨t, rfl, hrt⟩ := runs_of_step_some_none hs hr
      obtain ⟨t₁, es₁, eh₁, hsub₁, htail₁⟩ := ih t (by omega) hrt
      rcases htail₁ with ⟨hLw, _⟩ | ⟨bit, L', hLw, t₂, rfl, hrt₂⟩
      · cases hLw
      · injection hLw with hbw hLL
        subst hbw; subst hLL
        have ht1pos := subRun_pos hsub₁
        obtain ⟨u₁, es₂, eh₂, hsub₂, htail₂⟩ := ih t₂ (by omega) hrt₂
        refine ⟨1 + t₁ + u₁, es₂, eh₂, subRun_in hd hsub₁ hsub₂, ?_⟩
        rcases htail₂ with ⟨rfl, rfl⟩ | ⟨bit2, L2, rfl, u₂, rfl, hru₂⟩
        · exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr ⟨bit2, L2, rfl, u₂, by omega, hru₂⟩
    · have hsub := subRun_out hd
      have hs : step rule ⟨s, L, h⟩ = outward ns (2 * (h / 2) + w.toNat) L := by
        rw [step_eq_decode, hd]; rfl
      cases L with
      | nil =>
        have hk := (runs_of_step_none hs hr).1
        exact ⟨1, ns, 2 * (h / 2) + w.toNat, hsub, Or.inl ⟨rfl, hk⟩⟩
      | cons bit L' =>
        obtain ⟨t, rfl, hrt⟩ := runs_of_step_some_none hs hr
        exact ⟨1, ns, 2 * (h / 2) + w.toNat, hsub,
          Or.inr ⟨bit, L', rfl, t, by omega, hrt⟩⟩

lemma runs_none_to_subRun {rule : ℕ} {s : Bool} {h k : ℕ}
    (hr : Runs rule ⟨s, [], h⟩ k none) :
    ∃ es eh, SubRun rule s h k es eh := by
  obtain ⟨k₁, es, eh, hsub, htail⟩ := runs_none_decomp k hr
  rcases htail with ⟨_, rfl⟩ | ⟨_, _, hnil, _⟩
  · exact ⟨es, eh, hsub⟩
  · cases hnil

lemma subRun_inv {rule : ℕ} {s : Bool} {h k : ℕ} {es : Bool} {eh : ℕ}
    (hr : SubRun rule s h k es eh) :
    let (ns, w, isOut) := decodeStep rule s (h % 2)
    if isOut then k = 1 ∧ es = ns ∧ eh = 2 * (h / 2) + w.toNat
    else ∃ k₁ es₁ eh₁ k₂, k = 1 + k₁ + k₂ ∧
      SubRun rule ns (h / 2) k₁ es₁ eh₁ ∧
      SubRun rule es₁ (2 * eh₁ + w.toNat) k₂ es eh := by
  rcases hd : decodeStep rule s (h % 2) with ⟨ns, w, isOut⟩
  simp only []
  cases isOut
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : step rule ⟨s, [], h⟩ = some ⟨ns, [w], h / 2⟩ := by
      rw [step_eq_decode, hd]; rfl
    obtain ⟨t, hk, hrt⟩ := runs_of_step_some_none hs (hr [])
    obtain ⟨k₁, es₁, eh₁, hsub₁, htail₁⟩ := runs_none_decomp t hrt
    rcases htail₁ with ⟨hnil, _⟩ | ⟨bit, L', hcons, k₂, ht, hrt₂⟩
    · cases hnil
    · injection hcons with hbw hL'
      subst hbw; subst hL'
      obtain ⟨es₂, eh₂, hsub₂⟩ := runs_none_to_subRun hrt₂
      have hcomb := subRun_in hd hsub₁ hsub₂
      obtain ⟨_, rfl, rfl⟩ := subRun_det hcomb hr
      exact ⟨k₁, es₁, eh₁, k₂, by omega, hsub₁, hsub₂⟩
  · simp only [↓reduceIte]
    have hcand := subRun_out hd
    exact subRun_det hr hcand

lemma trailing_ones_decomp :
    ∀ n input : ℕ, input < 2 ^ n →
      ∃ k ≤ n, ∃ q, input = 2 ^ (k + 1) * q + (2 ^ k - 1) := by
  intro n
  induction n with
  | zero =>
    intro input hi
    have : input = 0 := by simpa using hi
    subst this
    exact ⟨0, le_rfl, 0, by simp⟩
  | succ n ih =>
    intro input hi
    by_cases hp : input % 2 = 0
    · refine ⟨0, Nat.zero_le _, input / 2, ?_⟩
      simp; omega
    · have hdiv : input / 2 < 2 ^ n := by
        rw [Nat.pow_succ] at hi; omega
      obtain ⟨k, hk, q, hq⟩ := ih (input / 2) hdiv
      refine ⟨k + 1, Nat.succ_le_succ hk, q, ?_⟩
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hpow1 : 2 ^ (k + 1 + 1) * q = 2 * (2 ^ (k + 1) * q) := by ring
      have hpow0 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

lemma subRun_1351 :
    ∀ k q : ℕ, SubRun 1351 false (2 ^ (k + 1) * q + (2 ^ k - 1)) (2 ^ (k + 2) - 3) true
      (2 ^ (k + 1) * q + (2 ^ k - 1)) := by
  intro k
  induction k with
  | zero =>
    intro q
    have hev : (2 ^ 1 * q + (2 ^ 0 - 1)) % 2 = 0 := by simp
    have hd : decodeStep 1351 false ((2 ^ 1 * q + (2 ^ 0 - 1)) % 2) = (true, false, true) := by
      rw [hev]; decide
    have hout := subRun_out hd
    have hval : 2 * ((2 ^ 1 * q + (2 ^ 0 - 1)) / 2) + false.toNat = 2 ^ 1 * q + (2 ^ 0 - 1) := by
      simp
    rw [hval] at hout
    simpa using hout
  | succ k ih =>
    intro q
    set x := 2 ^ (k + 1) * q + (2 ^ k - 1)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hx_eq : 2 ^ (k + 2) * q + (2 ^ (k + 1) - 1) = 2 * x + 1 := by
      dsimp [x]
      have p1 : 2 ^ (k + 2) * q = 2 * (2 ^ (k + 1) * q) := by ring
      have p2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [hx_eq]
    have hd1 : decodeStep 1351 false ((2 * x + 1) % 2) = (false, true, false) := by
      have : (2 * x + 1) % 2 = 1 := by omega
      rw [this]; decide
    have hd2 : decodeStep 1351 true ((2 * x + 1) % 2) = (false, false, false) := by
      have : (2 * x + 1) % 2 = 1 := by omega
      rw [this]; decide
    have hd3 : decodeStep 1351 true ((2 * x) % 2) = (true, true, true) := by
      have : (2 * x) % 2 = 0 := by omega
      rw [this]; decide
    have hdiv1 : (2 * x + 1) / 2 = x := by omega
    have hdiv0 : (2 * x) / 2 = x := by omega
    have hs3 : SubRun 1351 true (2 * x) 1 true (2 * x + 1) := by
      simpa [hdiv0] using subRun_out hd3
    have hs2 : SubRun 1351 true (2 * x + 1) (1 + (2 ^ (k + 2) - 3) + 1) true (2 * x + 1) :=
      subRun_in hd2 (by simpa [hdiv1] using ih q) (by simpa using hs3)
    have hs1 := subRun_in hd1 (by simpa [hdiv1] using ih q) (by simpa using hs2)
    have htime : 1 + (2 ^ (k + 2) - 3) + (1 + (2 ^ (k + 2) - 3) + 1) = 2 ^ (k + 3) - 3 := by
      have hp4 : 4 ≤ 2 ^ (k + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have p3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      omega
    rw [htime] at hs1
    exact hs1

lemma subRun_378 :
    ∀ k q : ℕ, SubRun 378 false (2 ^ (k + 1) * q + (2 ^ k - 1)) (2 ^ (k + 2) - 3) true
      (2 ^ (k + 1) * q + (2 ^ k - 1)) := by
  intro k
  induction k with
  | zero =>
    intro q
    have hev : (2 ^ 1 * q + (2 ^ 0 - 1)) % 2 = 0 := by simp
    have hd : decodeStep 378 false ((2 ^ 1 * q + (2 ^ 0 - 1)) % 2) = (true, false, true) := by
      rw [hev]; decide
    have hout := subRun_out hd
    have hval : 2 * ((2 ^ 1 * q + (2 ^ 0 - 1)) / 2) + false.toNat = 2 ^ 1 * q + (2 ^ 0 - 1) := by
      simp
    rw [hval] at hout
    simpa using hout
  | succ k ih =>
    intro q
    set x := 2 ^ (k + 1) * q + (2 ^ k - 1)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hx_eq : 2 ^ (k + 2) * q + (2 ^ (k + 1) - 1) = 2 * x + 1 := by
      dsimp [x]
      have p1 : 2 ^ (k + 2) * q = 2 * (2 ^ (k + 1) * q) := by ring
      have p2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [hx_eq]
    have hd1 : decodeStep 378 false ((2 * x + 1) % 2) = (false, false, false) := by
      have : (2 * x + 1) % 2 = 1 := by omega
      rw [this]; decide
    have hd2 : decodeStep 378 true ((2 * x) % 2) = (false, true, false) := by
      have : (2 * x) % 2 = 0 := by omega
      rw [this]; decide
    have hd3 : decodeStep 378 true ((2 * x + 1) % 2) = (true, true, true) := by
      have : (2 * x + 1) % 2 = 1 := by omega
      rw [this]; decide
    have hdiv1 : (2 * x + 1) / 2 = x := by omega
    have hdiv0 : (2 * x) / 2 = x := by omega
    have hs3 : SubRun 378 true (2 * x + 1) 1 true (2 * x + 1) := by
      simpa [hdiv1] using subRun_out hd3
    have hs2 : SubRun 378 true (2 * x) (1 + (2 ^ (k + 2) - 3) + 1) true (2 * x + 1) :=
      subRun_in hd2 (by simpa [hdiv0] using ih q) (by simpa using hs3)
    have hs1 := subRun_in hd1 (by simpa [hdiv1] using ih q) (by simpa using hs2)
    have htime : 1 + (2 ^ (k + 2) - 3) + (1 + (2 ^ (k + 2) - 3) + 1) = 2 ^ (k + 3) - 3 := by
      have hp4 : 4 ≤ 2 ^ (k + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have p3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      omega
    rw [htime] at hs1
    exact hs1

lemma allOnesWorst_378 (n : ℕ) : allOnesWorst 378 n (2 ^ (n + 2) - 3) := by
  refine ⟨?_, ?_⟩
  · simpa using (subRun_378 n 0) []
  · intro input hfits k hrun
    obtain ⟨t, ht, q, rfl⟩ := trailing_ones_decomp n input hfits.2
    have hexact := (subRun_378 t q) []
    have hk := runs_det hrun hexact
    subst hk
    have hp : 2 ^ (t + 2) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma allOnesWorst_1351 (n : ℕ) : allOnesWorst 1351 n (2 ^ (n + 2) - 3) := by
  refine ⟨?_, ?_⟩
  · simpa using (subRun_1351 n 0) []
  · intro input hfits k hrun
    obtain ⟨t, ht, q, rfl⟩ := trailing_ones_decomp n input hfits.2
    have hexact := (subRun_1351 t q) []
    have hk := runs_det hrun hexact
    subst hk
    have hp : 2 ^ (t + 2) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma subRun_1447_B :
    ∀ k q : ℕ, SubRun 1447 true (2 ^ (k + 1) * q + (2 ^ k - 1)) (2 * k + 1) true
      (2 ^ (k + 1) * q + (2 ^ (k + 1) - 1)) := by
  intro k
  induction k with
  | zero =>
    intro q
    have hev : (2 ^ 1 * q + (2 ^ 0 - 1)) % 2 = 0 := by simp
    have hd : decodeStep 1447 true ((2 ^ 1 * q + (2 ^ 0 - 1)) % 2) = (true, true, true) := by
      rw [hev]; decide
    simpa using subRun_out hd
  | succ k ih =>
    intro q
    set x := 2 ^ (k + 1) * q + (2 ^ k - 1)
    set y := 2 ^ (k + 1) * q + (2 ^ (k + 1) - 1)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hx_eq : 2 ^ (k + 2) * q + (2 ^ (k + 1) - 1) = 2 * x + 1 := by
      dsimp [x]
      have p1 : 2 ^ (k + 2) * q = 2 * (2 ^ (k + 1) * q) := by ring
      have p2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hy_eq : 2 ^ (k + 2) * q + (2 ^ (k + 2) - 1) = 2 * y + 1 := by
      dsimp [y]
      have p1 : 2 ^ (k + 2) * q = 2 * (2 ^ (k + 1) * q) := by ring
      have p2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      omega
    rw [hx_eq, hy_eq]
    have hd1 : decodeStep 1447 true ((2 * x + 1) % 2) = (true, false, false) := by
      have : (2 * x + 1) % 2 = 1 := by omega
      rw [this]; decide
    have hd2 : decodeStep 1447 true ((2 * y) % 2) = (true, true, true) := by
      have : (2 * y) % 2 = 0 := by omega
      rw [this]; decide
    have hdiv1 : (2 * x + 1) / 2 = x := by omega
    have hdiv0 : (2 * y) / 2 = y := by omega
    have hs2 : SubRun 1447 true (2 * y) 1 true (2 * y + 1) := by
      simpa [hdiv0] using subRun_out hd2
    have hs1 := subRun_in hd1 (by simpa [hdiv1] using ih q) (by simpa using hs2)
    have htime : 1 + (2 * k + 1) + 1 = 2 * (k + 1) + 1 := by omega
    rw [htime] at hs1
    exact hs1

lemma subRun_1447_B_ub {m h : ℕ} (hh : h < 2 ^ m) :
    ∃ t ≤ 2 * m + 1, ∃ eh < 2 ^ (m + 1), SubRun 1447 true h t true eh := by
  obtain ⟨k, hk, q, rfl⟩ := trailing_ones_decomp m h hh
  refine ⟨2 * k + 1, by omega, 2 ^ (k + 1) * q + (2 ^ (k + 1) - 1), ?_, subRun_1447_B k q⟩
  have hpos1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  by_cases hkm : k = m
  · subst hkm
    have hq0 : q = 0 := by
      by_contra hne
      have hge1 : 1 ≤ q := by omega
      have hmul : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * q := Nat.mul_le_mul_left _ hge1
      have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    subst hq0
    omega
  · have hlt : k + 1 ≤ m := by omega
    obtain ⟨r, hr⟩ := Nat.pow_dvd_pow 2 hlt
    have hqr : q < r := by
      by_contra hge
      push_neg at hge
      have hmul : 2 ^ (k + 1) * r ≤ 2 ^ (k + 1) * q := Nat.mul_le_mul_left _ hge
      omega
    have hq1 : 2 ^ (k + 1) * (q + 1) ≤ 2 ^ (k + 1) * r := Nat.mul_le_mul_left _ hqr
    have hexp : 2 ^ (k + 1) * (q + 1) = 2 ^ (k + 1) * q + 2 ^ (k + 1) := by ring
    have hm2 : 2 ^ m < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    omega

lemma subRun_1447_A_ones :
    ∀ n : ℕ, SubRun 1447 false (2 ^ n - 1) (2 * (n + 2) ^ 2 - 1) true (2 ^ (2 * n + 3) - 1) := by
  intro n
  induction n with
  | zero =>
    have hd1 : decodeStep 1447 false (0 % 2) = (true, true, false) := by decide
    have hb1 := subRun_1447_B 0 0
    have hb2 := subRun_1447_B 2 0
    have hs := subRun_in hd1 (by simpa using hb1) (by simpa using hb2)
    simpa using hs
  | succ n ih =>
    set x := 2 ^ n - 1
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hx_eq : 2 ^ (n + 1) - 1 = 2 * x + 1 := by
      dsimp [x]; rw [Nat.pow_succ]; omega
    rw [hx_eq]
    have hd1 : decodeStep 1447 false ((2 * x + 1) % 2) = (false, true, false) := by
      have : (2 * x + 1) % 2 = 1 := by omega
      rw [this]; decide
    have hdiv : (2 * x + 1) / 2 = x := by omega
    have hy_eq : 2 * (2 ^ (2 * n + 3) - 1) + 1 = 2 ^ (2 * n + 4) - 1 := by
      have hp : 1 ≤ 2 ^ (2 * n + 3) := Nat.one_le_pow _ 2 (by decide)
      have p1 : 2 ^ (2 * n + 4) = 2 * 2 ^ (2 * n + 3) := by ring
      omega
    have hb := subRun_1447_B (2 * n + 4) 0
    have hz_eq : 2 * (n + 1) + 3 = 2 * n + 5 := by omega
    rw [hz_eq]
    have hs := subRun_in hd1 (by simpa [hdiv] using ih) (by simpa [hy_eq] using hb)
    have htime : 1 + (2 * (n + 2) ^ 2 - 1) + (2 * (2 * n + 4) + 1) = 2 * (n + 1 + 2) ^ 2 - 1 := by
      have hge1 : 1 ≤ 2 * (n + 2) ^ 2 := by nlinarith
      have hpoly : 2 * (n + 2) ^ 2 + (2 * (2 * n + 4) + 1) + 1 = 2 * (n + 1 + 2) ^ 2 := by ring
      omega
    rw [htime] at hs
    exact hs

lemma subRun_1447_A_ub :
    ∀ n h : ℕ, h < 2 ^ n →
      ∃ t ≤ 2 * (n + 2) ^ 2 - 1, ∃ eh < 2 ^ (2 * n + 3), SubRun 1447 false h t true eh := by
  intro n
  induction n with
  | zero =>
    intro h hh
    have : h = 0 := by simpa using hh
    subst this
    exact ⟨7, by decide, 7, by decide, by simpa using subRun_1447_A_ones 0⟩
  | succ n ih =>
    intro h hh
    have hdiv : h / 2 < 2 ^ n := by rw [Nat.pow_succ] at hh; omega
    by_cases hp : h % 2 = 0
    · have hd1 : decodeStep 1447 false (h % 2) = (true, true, false) := by
        rw [hp]; decide
      obtain ⟨t₁, ht₁, eh₁, heh₁, hs₁⟩ := subRun_1447_B_ub hdiv
      have heh1_2 : 2 * eh₁ + 1 < 2 ^ (n + 2) := by
        have p1 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
        omega
      obtain ⟨t₂, ht₂, eh₂, heh₂, hs₂⟩ := subRun_1447_B_ub heh1_2
      have heh2_lt : eh₂ < 2 ^ (2 * (n + 1) + 3) := by
        have hle : n + 3 ≤ 2 * (n + 1) + 3 := by omega
        exact lt_of_lt_of_le heh₂ (Nat.pow_le_pow_right (by decide) hle)
      refine ⟨1 + t₁ + t₂, ?_, eh₂, heh2_lt, subRun_in hd1 hs₁ (by simpa using hs₂)⟩
      have hpoly : 1 + (2 * n + 1) + (2 * (n + 2) + 1) + 1 ≤ 2 * (n + 1 + 2) ^ 2 := by nlinarith
      omega
    · have hodd : h % 2 = 1 := by omega
      have hd1 : decodeStep 1447 false (h % 2) = (false, true, false) := by
        rw [hodd]; decide
      obtain ⟨t₁, ht₁, eh₁, heh₁, hs₁⟩ := ih (h / 2) hdiv
      have heh1_2 : 2 * eh₁ + 1 < 2 ^ (2 * n + 4) := by
        have p1 : 2 ^ (2 * n + 4) = 2 * 2 ^ (2 * n + 3) := by ring
        omega
      obtain ⟨t₂, ht₂, eh₂, heh₂, hs₂⟩ := subRun_1447_B_ub heh1_2
      have hz_eq : 2 * (n + 1) + 3 = 2 * n + 5 := by omega
      rw [hz_eq]
      refine ⟨1 + t₁ + t₂, ?_, eh₂, heh₂, subRun_in hd1 hs₁ (by simpa using hs₂)⟩
      have hge1 : 1 ≤ 2 * (n + 2) ^ 2 := by nlinarith
      have hpoly : 2 * (n + 2) ^ 2 + (2 * (2 * n + 4) + 1) + 1 = 2 * (n + 1 + 2) ^ 2 := by ring
      omega

lemma allOnesWorst_1447 (n : ℕ) : allOnesWorst 1447 n (2 * (n + 2) ^ 2 - 1) := by
  refine ⟨?_, ?_⟩
  · exact (subRun_1447_A_ones n) []
  · intro input hfits k hrun
    obtain ⟨t, ht, eh, _, hsub⟩ := subRun_1447_A_ub n input hfits.2
    have hk := runs_det hrun (hsub [])
    omega

end V11A393317


namespace V11R8Test

open OMA.S_oeis_a393317
open V11SoundTest

def keyIdx8 (s : Bool) (r8 : ℕ) : ℕ := (if s then 8 else 0) + r8

lemma keyIdx8_false (r8 : ℕ) : keyIdx8 false r8 = r8 := Nat.zero_add r8

lemma keyIdx8_lt {s : Bool} {r8 : ℕ} (hr : r8 < 8) : keyIdx8 s r8 < 16 := by
  interval_cases r8 <;> cases s <;> decide

lemma keyIdx8_s {s : Bool} {r8 : ℕ} (hr : r8 < 8) : Nat.ble 8 (keyIdx8 s r8) = s := by
  interval_cases r8 <;> cases s <;> decide

lemma keyIdx8_r8 {s : Bool} {r8 : ℕ} (hr : r8 < 8) : Nat.land (keyIdx8 s r8) 7 = r8 := by
  interval_cases r8 <;> cases s <;> decide

structure Arr16 (α : Type) where
  (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 : α)

def Arr16.get {α : Type} (a : Arr16 α) : ℕ → α
  | 0 => a.e0 | 1 => a.e1 | 2 => a.e2 | 3 => a.e3
  | 4 => a.e4 | 5 => a.e5 | 6 => a.e6 | 7 => a.e7
  | 8 => a.e8 | 9 => a.e9 | 10 => a.e10 | 11 => a.e11
  | 12 => a.e12 | 13 => a.e13 | 14 => a.e14 | _ => a.e15

def buildArr16 {α : Type} (f : ℕ → α) : Arr16 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

lemma buildArr16_get {α : Type} (f : ℕ → α) {k : ℕ} (hk : k < 16) :
    (buildArr16 f).get k = f k := by
  interval_cases k <;> rfl

lemma testBit_u16 (r1 k eo : ℕ) (heo : eo < 16) :
    Nat.testBit (Nat.land (Nat.shiftRight r1 (16 * k)) 0xffff) eo =
      Nat.testBit r1 (16 * k + eo) := by
  change Nat.testBit ((r1 >>> (16 * k)) &&& 0xffff) eo = Nat.testBit r1 (16 * k + eo)
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hff : Nat.testBit 0xffff eo = true := by interval_cases eo <;> decide
  rw [hff, Bool.and_true]

lemma low8_all_true {m : ℕ} (hm : Nat.beq (Nat.land m 0xff) 0xff = true) {r8 : ℕ} (hr : r8 < 8) :
    Nat.testBit m r8 = true := by
  have heq : m &&& 0xff = 0xff := Nat.eq_of_beq_eq_true hm
  have ht : Nat.testBit (m &&& 0xff) r8 = Nat.testBit 0xff r8 := congrArg (fun x => Nat.testBit x r8) heq
  rw [Nat.testBit_and] at ht
  have hf : Nat.testBit 0xff r8 = true := by interval_cases r8 <;> decide
  rw [hf] at ht
  cases hm_b : Nat.testBit m r8 <;> simp_all

lemma eh1_step_decomp8 (eh1 : ℕ) (w : Bool) :
    2 * eh1 + w.toNat =
      8 * (2 * (Nat.shiftRight eh1 3) + Nat.land (Nat.shiftRight eh1 2) 1) +
      (2 * (Nat.land eh1 3) + w.toNat) ∧
    2 * (Nat.land eh1 3) + w.toNat < 8 := by
  rw [shiftRight_3, shiftRight_2, land_eq_mod_2, land_eq_mod_4]
  have bw : w.toNat ≤ 1 := by cases w <;> decide
  omega

lemma h8_mod2 (q r8 : ℕ) : Nat.testBit (8 * q + r8) 0 = Nat.testBit r8 0 := by
  rw [testBit_zero_eq, testBit_zero_eq]
  have : (8 * q + r8) % 2 = r8 % 2 := by omega
  rw [this]

lemma h8_div2 (q r8 : ℕ) : (8 * q + r8) / 2 = 4 * q + Nat.shiftRight r8 1 := by
  rw [shiftRight_1]; omega

lemma r8_lin_le_exp : ∀ j : ℕ, 20 * (j + 2) + 60 + 3 ≤ 2 ^ (j + 7) := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j + 1 + 7 = (j + 7) + 1 by omega, Nat.pow_succ]; omega

def decodeR8One (sw : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.land sw 0xf,
   Nat.land (Nat.shiftRight sw 4) 0x3f,
   Nat.land (Nat.shiftRight sw 10) 0x3f,
   Nat.land (Nat.shiftRight sw 16) 0xff)

def unpackR8All (cert : ℕ) : Arr16 (ℕ × ℕ × ℕ × ℕ) :=
  let c0 := Nat.shiftRight cert 304
  buildArr16 fun k => decodeR8One (Nat.land (Nat.shiftRight c0 (24 * k)) 0xffffff)

def Wlin8Val (sl : Arr16 (ℕ × ℕ × ℕ × ℕ)) (k m : ℕ) : ℕ :=
  let (a, b, _, _) := sl.get k; a * m + b

def Tlin8Val (sl : Arr16 (ℕ × ℕ × ℕ × ℕ)) (k m : ℕ) : ℕ :=
  let (_, _, q, u) := sl.get k; q * m + u

def checkAct0R8 (rule halt0 act0 act1 r1 : ℕ) (ev0 : Arr16 (Option (ℕ × Bool × ℕ))) : Bool :=
  allRange 16 fun k =>
    if !(Nat.testBit act0 k) then true
    else
      let s := Nat.ble 8 k
      let r8 := Nat.land k 7
      if Nat.testBit halt0 k then
        match ev0.get k with | some _ => true | none => false
      else
        let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit r8 0)
        if isOut then false
        else
          let kSub := keyIdx8 ns (Nat.shiftRight r8 1)
          Nat.testBit act0 kSub &&
          (if !(Nat.testBit halt0 kSub) then true
           else
             match ev0.get kSub with
             | none => false
             | some (_, es1, eh1) =>
               let q2 := 2 * (Nat.shiftRight eh1 3) + Nat.land (Nat.shiftRight eh1 2) 1
               let r8_2 := 2 * (Nat.land eh1 3) + w.toNat
               let k2 := keyIdx8 es1 r8_2
               if Nat.beq q2 0 then Nat.testBit act0 k2 && !(Nat.testBit halt0 k2)
               else Nat.testBit act1 k2 && Nat.beq (Nat.land (Nat.shiftRight r1 (16 * k2)) 0xffff) 0)

def r1Mask256 : ℕ := Nat.shiftLeft 1 256 - 1

def checkR8Lin (rule cert : ℕ) : Bool :=
  let halt0 := Nat.land cert 0xffff
  let act0 := Nat.land (Nat.shiftRight cert 16) 0xffff
  let act1 := Nat.land (Nat.shiftRight cert 32) 0xffff
  let r1 := Nat.land (Nat.shiftRight cert 48) r1Mask256
  let sl := unpackR8All cert
  let ev0 := buildArr16 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 34 rule (Nat.ble 8 k) (Nat.land k 7)
    else none
  let W (k m : ℕ) : ℕ := let (a, b, _, _) := sl.get k; a * m + b
  let T (k m : ℕ) : ℕ := let (_, _, q, u) := sl.get k; q * m + u
  Nat.beq (Nat.land act0 0xff) 0xff && Nat.beq (Nat.land act1 0xff) 0xff &&
  checkAct0R8 rule halt0 act0 act1 r1 ev0 &&
  (allRange 16 fun k =>
    if !(Nat.testBit act1 k) then true
    else
      let s := Nat.ble 8 k
      let r8 := Nat.land k 7
      let (ak, bk, qk, uk) := sl.get k
      let (ns, w, isOut) := decodeStepFast rule s (Nat.testBit r8 0)
      let rkMask := Nat.land (Nat.shiftRight r1 (16 * k)) 0xffff
      if isOut then
        let eo := keyIdx8 ns (2 * (Nat.shiftRight r8 1) + w.toNat)
        Nat.testBit rkMask eo && Nat.ble 1 ak && Nat.ble 1 (qk + uk)
      else
        (allRange 2 fun bit =>
          let r8Sub := 4 * bit + Nat.shiftRight r8 1
          let k1 := keyIdx8 ns r8Sub
          Nat.testBit act0 k1 &&
          (if !(Nat.testBit halt0 k1) then true
           else
             match ev0.get k1 with
             | none => false
             | some (t1, es1, eh1) =>
               let q2 := 2 * (Nat.shiftRight eh1 3) + Nat.land (Nat.shiftRight eh1 2) 1
               let r8_2 := 2 * (Nat.land eh1 3) + w.toNat
               let k2 := keyIdx8 es1 r8_2
               if Nat.beq q2 0 then
                 Nat.testBit act0 k2 &&
                 (if !(Nat.testBit halt0 k2) then true
                  else
                    match ev0.get k2 with
                    | none => false
                    | some (t2, es2, eh2) =>
                      let eo := keyIdx8 es2 (Nat.land eh2 7)
                      Nat.testBit rkMask eo && Nat.ble (Nat.shiftRight eh2 3 + 1) (Nat.shiftLeft 1 (W k 1)) && Nat.ble (1 + t1 + t2) (T k 1))
               else
                 let m2 := bitlen (Nat.shiftRight eh1 3) + 1
                 let rk2Mask := Nat.land (Nat.shiftRight r1 (16 * k2)) 0xffff
                 Nat.ble (q2 + 1) (Nat.shiftLeft 1 m2) && Nat.testBit act1 k2 &&
                 (if Nat.beq rk2Mask 0 then true
                  else Nat.beq (Nat.land rk2Mask rkMask) rk2Mask && Nat.ble (W k2 m2) (W k 1) && Nat.ble (1 + t1 + T k2 m2) (T k 1)))) &&
        (allRange 2 fun bit =>
          let r8Sub := 4 * bit + Nat.shiftRight r8 1
          let k1 := keyIdx8 ns r8Sub
          let (a1, b1, q1, u1) := sl.get k1
          let rk1Mask := Nat.land (Nat.shiftRight r1 (16 * k1)) 0xffff
          Nat.testBit act1 k1 &&
          (allRange 16 fun eo1 =>
            if !(Nat.testBit rk1Mask eo1) then true
            else
              let es1 := Nat.ble 8 eo1
              let ep8_1 := Nat.land eo1 7
              let r8_2 := 2 * (Nat.land ep8_1 3) + w.toNat
              let k2 := keyIdx8 es1 r8_2
              let rk2Mask := Nat.land (Nat.shiftRight r1 (16 * k2)) 0xffff
              Nat.testBit act1 k2 &&
              (if Nat.beq rk2Mask 0 then true
               else
                 let (a2, b2, q2c, u2) := sl.get k2
                 let c0 := a1 + b1 + 1
                 Nat.beq (Nat.land rk2Mask rkMask) rk2Mask &&
                 Nat.ble (a2 * a1) ak &&
                 Nat.ble (a2 * c0 + b2) (2 * ak + bk) &&
                 Nat.ble (q1 + q2c * a1) qk &&
                 Nat.ble (1 + (q1 + u1) + (q2c * c0 + u2)) (2 * qk + uk))))) &&
  (allRange 2 fun r8 =>
    if !(Nat.testBit halt0 r8) then true
    else match ev0.get r8 with | some (t0, _, _) => Nat.ble t0 17 | none => false) &&
  (allRange 4 fun r8 =>
    if !(Nat.testBit halt0 r8) then true
    else match ev0.get r8 with | some (t0, _, _) => Nat.ble t0 31 | none => false) &&
  (allRange 8 fun r8 =>
    (if !(Nat.testBit halt0 r8) then true
     else match ev0.get r8 with | some (t0, _, _) => Nat.ble t0 49 | none => false) &&
    (if Nat.beq (Nat.land (Nat.shiftRight r1 (16 * r8)) 0xffff) 0 then true
     else
       let (_, _, qk, uk) := sl.get r8
       Nat.ble (T r8 1) 71 && Nat.ble qk 20 && Nat.ble uk 60))

lemma checkR8Lin_inv {rule cert : ℕ} (hchk : checkR8Lin rule cert = true) :
    let halt0 := Nat.land cert 0xffff
    let act0 := Nat.land (Nat.shiftRight cert 16) 0xffff
    let act1 := Nat.land (Nat.shiftRight cert 32) 0xffff
    let r1 := Nat.land (Nat.shiftRight cert 48) r1Mask256
    let sl := unpackR8All cert
    ∀ kSteps : ℕ, ∀ m : ℕ, ∀ s : Bool, ∀ q r8 : ℕ, r8 < 8 → q < 2 ^ m →
      ∀ es : Bool, ∀ eh : ℕ, SubRun rule s (8 * q + r8) kSteps es eh →
        (m = 0 → Nat.testBit act0 (keyIdx8 s r8) = true →
          Nat.testBit halt0 (keyIdx8 s r8) = true ∧
          evalSubFuel 34 rule s r8 = some (kSteps, es, eh)) ∧
        (1 ≤ m → Nat.testBit act1 (keyIdx8 s r8) = true →
          Nat.testBit r1 (16 * keyIdx8 s r8 + keyIdx8 es (eh % 8)) = true ∧
          eh / 8 < 2 ^ Wlin8Val sl (keyIdx8 s r8) m ∧
          kSteps ≤ Tlin8Val sl (keyIdx8 s r8) m) := by
  unfold checkR8Lin at hchk
  dsimp only [] at hchk ⊢
  set halt0 := Nat.land cert 0xffff
  set act0 := Nat.land (Nat.shiftRight cert 16) 0xffff
  set act1 := Nat.land (Nat.shiftRight cert 32) 0xffff
  set r1 := Nat.land (Nat.shiftRight cert 48) r1Mask256
  set sl := unpackR8All cert
  set ev0 := buildArr16 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 34 rule (Nat.ble 8 k) (Nat.land k 7)
    else none
  set W := Wlin8Val sl
  set T := Tlin8Val sl
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _⟩, h_act0⟩, h_act1⟩, _⟩, _⟩, _⟩
  rw [checkAct0R8, allRange_iff] at h_act0
  rw [allRange_iff] at h_act1
  intro kSteps
  induction kSteps using Nat.strong_induction_on with
  | h kSteps ih =>
    intro m s q r8 hr8 hqm es eh hsub
    have hk_lt : keyIdx8 s r8 < 16 := keyIdx8_lt hr8
    have hk_s : Nat.ble 8 (keyIdx8 s r8) = s := keyIdx8_s hr8
    have hk_r8 : Nat.land (keyIdx8 s r8) 7 = r8 := keyIdx8_r8 hr8
    have heo_lt : keyIdx8 es (eh % 8) < 16 := keyIdx8_lt (by omega)
    constructor
    · intro hm0 hact0_k
      subst hm0
      have hq0 : q = 0 := by simpa using hqm
      subst hq0
      have hsub0 : SubRun rule s r8 kSteps es eh := by simpa using hsub
      have hc0 := h_act0 (keyIdx8 s r8) hk_lt
      rw [hact0_k] at hc0
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk_s, hk_r8] at hc0
      cases hh0 : Nat.testBit halt0 (keyIdx8 s r8) with
      | true =>
        rw [hh0] at hc0
        simp only [↓reduceIte] at hc0
        have hev_eq : ev0.get (keyIdx8 s r8) = evalSubFuel 34 rule s r8 := by
          rw [buildArr16_get _ hk_lt]; simp [hact0_k, hh0, hk_s, hk_r8]
        rw [hev_eq] at hc0
        cases hev : evalSubFuel 34 rule s r8 with
        | none => rw [hev] at hc0; cases hc0
        | some val =>
          rcases val with ⟨t0, es0, eh0⟩
          obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub0 (evalSubFuel_sound 34 _ _ _ _ _ _ hev)
          exact ⟨rfl, rfl⟩
      | false =>
        rw [hh0] at hc0
        simp only [Bool.false_eq_true, ↓reduceIte] at hc0
        have hinv := subRun_invF hsub0
        rcases hd : decodeStepFast rule s (Nat.testBit r8 0) with ⟨ns, w, isOut⟩
        rw [hd] at hc0 hinv
        cases isOut
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc0 hinv
          rcases hc0 with ⟨hact0_sub, hc0_rest⟩
          obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
          have hk1_pos := subRun_pos hsub₁
          have hk2_pos := subRun_pos hsub₂
          have hr8_div_lt : r8 / 2 < 8 := by omega
          rw [shiftRight_1] at hact0_sub hc0_rest
          obtain ⟨hhalt_sub, hev_sub⟩ := (ih k₁ (by omega) 0 ns 0 (r8 / 2) hr8_div_lt (by decide) es₁ eh₁ (by simpa using hsub₁)).1 rfl hact0_sub
          rw [hhalt_sub] at hc0_rest
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc0_rest
          have hev_sub_get : ev0.get (keyIdx8 ns (r8 / 2)) = some (k₁, es₁, eh₁) := by
            have hlt_sub : keyIdx8 ns (r8 / 2) < 16 := keyIdx8_lt hr8_div_lt
            rw [buildArr16_get _ hlt_sub]
            simp [hact0_sub, hhalt_sub, keyIdx8_s hr8_div_lt, keyIdx8_r8 hr8_div_lt, hev_sub]
          rw [hev_sub_get] at hc0_rest
          dsimp only [] at hc0_rest
          obtain ⟨hdecomp2, hr8_2_lt⟩ := eh1_step_decomp8 eh₁ w
          set q2 := 2 * Nat.shiftRight eh₁ 3 + Nat.land (Nat.shiftRight eh₁ 2) 1
          set r8_2 := 2 * Nat.land eh₁ 3 + w.toNat
          rw [hdecomp2] at hsub₂
          by_cases hq2 : q2 = 0
          · have hbq2 : Nat.beq q2 0 = true := V11SoundTest.beq_eq_decide q2 0 ▸ decide_eq_true hq2
            rw [hbq2] at hc0_rest
            simp only [↓reduceIte, Bool.and_eq_true] at hc0_rest
            rw [hq2] at hsub₂
            obtain ⟨hh2, _⟩ := (ih k₂ (by omega) 0 es₁ 0 r8_2 hr8_2_lt (by decide) es eh (by simpa using hsub₂)).1 rfl hc0_rest.1
            rw [hh2] at hc0_rest; exact absurd hc0_rest.2 (by decide)
          · have hbq2 : Nat.beq q2 0 = false := by rw [V11SoundTest.beq_eq_decide]; exact decide_eq_false hq2
            rw [hbq2] at hc0_rest
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc0_rest
            have hr1_hit := ((ih k₂ (by omega) (Nat.log2 q2 + 1) es₁ q2 r8_2 hr8_2_lt Nat.lt_log2_self es eh hsub₂).2 (by omega) hc0_rest.1).1
            have hzero := mask_zero_testBit_false (eo := keyIdx8 es (eh % 8)) hc0_rest.2
            rw [testBit_u16 _ _ _ heo_lt, hr1_hit] at hzero
            cases hzero
        · simp at hc0
    · intro hm1 hact1_k
      have hc1 := h_act1 (keyIdx8 s r8) hk_lt
      rw [hact1_k] at hc1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk_s, hk_r8] at hc1
      rcases hsl_k : sl.get (keyIdx8 s r8) with ⟨ak, bk, qk, uk⟩
      rw [hsl_k] at hc1
      dsimp only [] at hc1
      have hinv := subRun_invF hsub
      rw [h8_mod2, h8_div2 q r8] at hinv
      rcases hd : decodeStepFast rule s (Nat.testBit r8 0) with ⟨ns, w, isOut⟩
      rw [hd] at hc1 hinv
      cases isOut
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc1 hinv
        rcases hc1 with ⟨hc1_m1, hc1_m2⟩
        rw [allRange_iff] at hc1_m1 hc1_m2
        obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
        have hk1_pos := subRun_pos hsub₁
        have hk2_pos := subRun_pos hsub₂
        by_cases hm_eq1 : m = 1
        · subst hm_eq1
          have hq_lt2 : q < 2 := by simpa using hqm
          have hc_bit := hc1_m1 q hq_lt2
          simp only [Bool.and_eq_true] at hc_bit
          rcases hc_bit with ⟨hact0_k1, hc_bit_rest⟩
          set r8Sub := 4 * q + Nat.shiftRight r8 1
          have hr8Sub_lt : r8Sub < 8 := by dsimp only [r8Sub]; rw [shiftRight_1]; omega
          obtain ⟨hhalt_k1, hev_k1⟩ := (ih k₁ (by omega) 0 ns 0 r8Sub hr8Sub_lt (by decide) es₁ eh₁ (by simpa using hsub₁)).1 rfl hact0_k1
          rw [hhalt_k1] at hc_bit_rest
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc_bit_rest
          have hev_k1_get : ev0.get (keyIdx8 ns r8Sub) = some (k₁, es₁, eh₁) := by
            have hlt1 : keyIdx8 ns r8Sub < 16 := keyIdx8_lt hr8Sub_lt
            rw [buildArr16_get _ hlt1]
            simp [hact0_k1, hhalt_k1, keyIdx8_s hr8Sub_lt, keyIdx8_r8 hr8Sub_lt, hev_k1]
          rw [hev_k1_get] at hc_bit_rest
          dsimp only [] at hc_bit_rest
          obtain ⟨hdecomp2, hr8_2_lt⟩ := eh1_step_decomp8 eh₁ w
          set q2 := 2 * Nat.shiftRight eh₁ 3 + Nat.land (Nat.shiftRight eh₁ 2) 1
          set r8_2 := 2 * Nat.land eh₁ 3 + w.toNat
          rw [hdecomp2] at hsub₂
          by_cases hq2 : q2 = 0
          · have hbq2 : Nat.beq q2 0 = true := V11SoundTest.beq_eq_decide q2 0 ▸ decide_eq_true hq2
            rw [hbq2] at hc_bit_rest
            simp only [↓reduceIte, Bool.and_eq_true] at hc_bit_rest
            rw [hq2] at hsub₂
            obtain ⟨hhalt_k2, hev_k2⟩ := (ih k₂ (by omega) 0 es₁ 0 r8_2 hr8_2_lt (by decide) es eh (by simpa using hsub₂)).1 rfl hc_bit_rest.1
            have hc2_rest := hc_bit_rest.2
            rw [hhalt_k2] at hc2_rest
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc2_rest
            have hev_k2_get : ev0.get (keyIdx8 es₁ r8_2) = some (k₂, es, eh) := by
              have hlt2 : keyIdx8 es₁ r8_2 < 16 := keyIdx8_lt hr8_2_lt
              rw [buildArr16_get _ hlt2]
              simp [hc_bit_rest.1, hhalt_k2, keyIdx8_s hr8_2_lt, keyIdx8_r8 hr8_2_lt, hev_k2]
            rw [hev_k2_get] at hc2_rest
            have hland7 : Nat.land eh 7 = eh % 8 := land_eq_mod_8 eh
            simp only [Bool.and_eq_true, Nat.ble_eq, shiftRight_3, shiftLeft_1, hland7] at hc2_rest
            rcases hc2_rest with ⟨⟨hr1_ok, hw_ok⟩, ht_ok⟩
            rw [testBit_u16 _ _ _ heo_lt] at hr1_ok
            have hwk1 : W (keyIdx8 s r8) 1 = ak * 1 + bk := by dsimp [W, Wlin8Val]; rw [hsl_k]
            have htk1 : T (keyIdx8 s r8) 1 = qk * 1 + uk := by dsimp [T, Tlin8Val]; rw [hsl_k]
            rw [hwk1, htk1]
            exact ⟨hr1_ok, by omega, by omega⟩
          · have hbq2 : Nat.beq q2 0 = false := by rw [V11SoundTest.beq_eq_decide]; exact decide_eq_false hq2
            rw [hbq2] at hc_bit_rest
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, shiftLeft_1] at hc_bit_rest
            rcases hc_bit_rest with ⟨⟨hq2_lt, hact1_k2⟩, hc2_mask⟩
            set m2 := bitlen (Nat.shiftRight eh₁ 3) + 1
            obtain ⟨hr1_2, hw_2, ht_2⟩ := (ih k₂ (by omega) m2 es₁ q2 r8_2 hr8_2_lt (by omega) es eh hsub₂).2 (by omega) hact1_k2
            set rk2Mask := Nat.land (Nat.shiftRight r1 (16 * keyIdx8 es₁ r8_2)) 0xffff
            cases hz2 : Nat.beq rk2Mask 0 with
            | true =>
              have hfalse := mask_zero_testBit_false (eo := keyIdx8 es (eh % 8)) hz2
              rw [testBit_u16 _ _ _ heo_lt, hr1_2] at hfalse; cases hfalse
            | false =>
              rw [hz2] at hc2_mask
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc2_mask
              rcases hc2_mask with ⟨⟨hsub_m, hw_le⟩, ht_le⟩
              have hr1_2_u16 : Nat.testBit rk2Mask (keyIdx8 es (eh % 8)) = true := by
                rw [testBit_u16 _ _ _ heo_lt]; exact hr1_2
              have hr1_ok_u16 := mask_subset_testBit hsub_m hr1_2_u16
              rw [testBit_u16 _ _ _ heo_lt] at hr1_ok_u16
              have hwk1 : W (keyIdx8 s r8) 1 = ak * 1 + bk := by dsimp [W, Wlin8Val]; rw [hsl_k]
              have htk1 : T (keyIdx8 s r8) 1 = qk * 1 + uk := by dsimp [T, Tlin8Val]; rw [hsl_k]
              change W (keyIdx8 es₁ r8_2) m2 ≤ ak * 1 + bk at hw_le
              change 1 + k₁ + T (keyIdx8 es₁ r8_2) m2 ≤ qk * 1 + uk at ht_le
              rw [hwk1, htk1]
              exact ⟨hr1_ok_u16, lt_of_lt_of_le hw_2 (Nat.pow_le_pow_right (by decide) hw_le), by omega⟩
        · obtain ⟨d_m, rfl⟩ : ∃ d_m, m = d_m + 2 := ⟨m - 2, by omega⟩
          have hq_div_lt : q / 2 < 2 ^ (d_m + 1) := by
            rw [show d_m + 2 = (d_m + 1) + 1 by omega, Nat.pow_succ] at hqm; omega
          have hq_mod_lt : q % 2 < 2 := by omega
          set r8Sub := 4 * (q % 2) + Nat.shiftRight r8 1
          have hr8Sub_lt : r8Sub < 8 := by dsimp only [r8Sub]; rw [shiftRight_1]; omega
          have h1_eq : 4 * q + Nat.shiftRight r8 1 = 8 * (q / 2) + r8Sub := by dsimp only [r8Sub]; omega
          rw [h1_eq] at hsub₁
          have hc_bit := hc1_m2 (q % 2) hq_mod_lt
          simp only [Bool.and_eq_true] at hc_bit
          rcases hc_bit with ⟨hact1_k1, hc_eo1_all⟩
          rw [allRange_iff] at hc_eo1_all
          obtain ⟨hr1_1, hw_1, ht_1⟩ := (ih k₁ (by omega) (d_m + 1) ns (q / 2) r8Sub hr8Sub_lt hq_div_lt es₁ eh₁ hsub₁).2 (by omega) hact1_k1
          set eo1 := keyIdx8 es₁ (eh₁ % 8)
          have heo1_lt : eo1 < 16 := keyIdx8_lt (by omega)
          have hc_eo1 := hc_eo1_all eo1 heo1_lt
          have hrk1_true : Nat.testBit (Nat.land (Nat.shiftRight r1 (16 * keyIdx8 ns r8Sub)) 0xffff) eo1 = true := by
            rw [testBit_u16 _ _ _ heo1_lt]; exact hr1_1
          rw [hrk1_true] at hc_eo1
          dsimp only [eo1] at hc_eo1
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            keyIdx8_s (by omega : eh₁ % 8 < 8), keyIdx8_r8 (by omega : eh₁ % 8 < 8), Bool.and_eq_true] at hc_eo1
          rcases hc_eo1 with ⟨hact1_k2, hc_eo2_rest⟩
          obtain ⟨hdecomp2, hr8_2_lt⟩ := eh1_step_decomp8 eh₁ w
          set q2 := 2 * Nat.shiftRight eh₁ 3 + Nat.land (Nat.shiftRight eh₁ 2) 1
          have hr8_2_eq : 2 * Nat.land (eh₁ % 8) 3 + w.toNat = 2 * Nat.land eh₁ 3 + w.toNat := by
            rw [land_eq_mod_4, land_eq_mod_4]; omega
          rw [hr8_2_eq] at hact1_k2 hc_eo2_rest
          set r8_2 := 2 * Nat.land eh₁ 3 + w.toNat
          rw [hdecomp2] at hsub₂
          set w1 := W (keyIdx8 ns r8Sub) (d_m + 1)
          have hq2_lt : q2 < 2 ^ (w1 + 1) := by
            dsimp only [q2]; rw [shiftRight_3, shiftRight_2, land_eq_mod_2, Nat.pow_succ]; omega
          obtain ⟨hr1_2, hw_2, ht_2⟩ := (ih k₂ (by omega) (w1 + 1) es₁ q2 r8_2 hr8_2_lt hq2_lt es eh hsub₂).2 (by omega) hact1_k2
          set rk2Mask := Nat.land (Nat.shiftRight r1 (16 * keyIdx8 es₁ r8_2)) 0xffff
          cases hz2 : Nat.beq rk2Mask 0 with
          | true =>
            have hfalse := mask_zero_testBit_false (eo := keyIdx8 es (eh % 8)) hz2
            rw [testBit_u16 _ _ _ heo_lt, hr1_2] at hfalse; cases hfalse
          | false =>
            rw [hz2] at hc_eo2_rest
            simp only [Bool.false_eq_true, ↓reduceIte] at hc_eo2_rest
            rcases hsl_1 : sl.get (keyIdx8 ns r8Sub) with ⟨a1, b1, q1, u1⟩
            rcases hsl_2 : sl.get (keyIdx8 es₁ r8_2) with ⟨a2, b2, q2c, u2⟩
            rw [hsl_1, hsl_2] at hc_eo2_rest
            dsimp only [] at hc_eo2_rest
            simp only [Bool.and_eq_true, Nat.ble_eq] at hc_eo2_rest
            rcases hc_eo2_rest with ⟨⟨⟨⟨hsub_m, hw_sl⟩, hw_cst⟩, ht_q⟩, ht_r⟩
            have hr1_2_u16 : Nat.testBit rk2Mask (keyIdx8 es (eh % 8)) = true := by
              rw [testBit_u16 _ _ _ heo_lt]; exact hr1_2
            have hr1_ok_u16 := mask_subset_testBit hsub_m hr1_2_u16
            rw [testBit_u16 _ _ _ heo_lt] at hr1_ok_u16
            have hw1_eq : w1 = a1 * (d_m + 1) + b1 := by dsimp [w1, W, Wlin8Val]; rw [hsl_1]
            have hw2_eq : W (keyIdx8 es₁ r8_2) (w1 + 1) = a2 * (w1 + 1) + b2 := by dsimp [W, Wlin8Val]; rw [hsl_2]
            have hwk_eq : W (keyIdx8 s r8) (d_m + 2) = ak * (d_m + 2) + bk := by dsimp [W, Wlin8Val]; rw [hsl_k]
            have hw_dom : W (keyIdx8 es₁ r8_2) (w1 + 1) ≤ W (keyIdx8 s r8) (d_m + 2) := by
              rw [hw2_eq, hw1_eq, hwk_eq]
              have h_wd := Nat.mul_le_mul_right d_m hw_sl
              have h_wl : a2 * (a1 * (d_m + 1) + b1 + 1) + b2 = (a2 * a1) * d_m + (a2 * (a1 + b1 + 1) + b2) := by ring
              have h_wr : ak * (d_m + 2) + bk = ak * d_m + (2 * ak + bk) := by ring
              omega
            have ht1_eq : T (keyIdx8 ns r8Sub) (d_m + 1) = q1 * (d_m + 1) + u1 := by dsimp [T, Tlin8Val]; rw [hsl_1]
            have ht2_eq : T (keyIdx8 es₁ r8_2) (w1 + 1) = q2c * (w1 + 1) + u2 := by dsimp [T, Tlin8Val]; rw [hsl_2]
            have htk_eq : T (keyIdx8 s r8) (d_m + 2) = qk * (d_m + 2) + uk := by dsimp [T, Tlin8Val]; rw [hsl_k]
            have ht_dom : 1 + k₁ + k₂ ≤ T (keyIdx8 s r8) (d_m + 2) := by
              rw [ht1_eq] at ht_1; rw [ht2_eq, hw1_eq] at ht_2; rw [htk_eq]
              have h_td := Nat.mul_le_mul_right d_m ht_q
              have h_tl : 1 + (q1 * (d_m + 1) + u1) + (q2c * (a1 * (d_m + 1) + b1 + 1) + u2) =
                  (q1 + q2c * a1) * d_m + (1 + (q1 + u1) + (q2c * (a1 + b1 + 1) + u2)) := by ring
              have h_tr : qk * (d_m + 2) + uk = qk * d_m + (2 * qk + uk) := by ring
              omega
            exact ⟨hr1_ok_u16, lt_of_lt_of_le hw_2 (Nat.pow_le_pow_right (by decide) hw_dom), ht_dom⟩
      · simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hc1 hinv
        rcases hc1 with ⟨⟨hr1_out, hak⟩, hqu⟩
        rcases hinv with ⟨rfl, rfl, rfl⟩
        have bw : w.toNat ≤ 1 := by cases w <;> decide
        have heh_mod : (2 * (4 * q + Nat.shiftRight r8 1) + w.toNat) % 8 =
            2 * Nat.shiftRight r8 1 + w.toNat := by rw [shiftRight_1]; omega
        have heh_div : (2 * (4 * q + Nat.shiftRight r8 1) + w.toNat) / 8 = q := by rw [shiftRight_1]; omega
        rw [heh_mod, heh_div]
        have heo_out_lt : keyIdx8 es (2 * Nat.shiftRight r8 1 + w.toNat) < 16 := by
          apply keyIdx8_lt; rw [shiftRight_1]; omega
        rw [testBit_u16 _ _ _ heo_out_lt] at hr1_out
        have hw_le : m ≤ W (keyIdx8 s r8) m := by
          dsimp [W, Wlin8Val]; rw [hsl_k]; dsimp only []
          have := Nat.le_mul_of_pos_left m hak; omega
        have ht_le : 1 ≤ T (keyIdx8 s r8) m := by
          dsimp [T, Tlin8Val]; rw [hsl_k]; dsimp only []
          have := Nat.le_mul_of_pos_right qk hm1
          omega
        exact ⟨hr1_out, lt_of_lt_of_le hqm (Nat.pow_le_pow_right (by decide) hw_le), ht_le⟩

lemma checkR8Lin_sound {rule cert n input k : ℕ}
    (hchk : checkR8Lin rule cert = true)
    (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ (if n < 5 then 2 * (n + 2) ^ 2 - 1 else 2 ^ (n + 2) - 3) := by
  obtain ⟨es, eh, hsub⟩ := runs_none_to_subRun hrun
  have hinv := checkR8Lin_inv hchk
  unfold checkR8Lin at hchk
  dsimp only [] at hchk hinv
  set halt0 := Nat.land cert 0xffff
  set act0 := Nat.land (Nat.shiftRight cert 16) 0xffff
  set act1 := Nat.land (Nat.shiftRight cert 32) 0xffff
  set r1 := Nat.land (Nat.shiftRight cert 48) r1Mask256
  set sl := unpackR8All cert
  set ev0 := buildArr16 fun k =>
    if Nat.testBit act0 k && Nat.testBit halt0 k then evalSubFuel 34 rule (Nat.ble 8 k) (Nat.land k 7)
    else none
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨h_a0f, h_a1f⟩, _⟩, _⟩, h_b1⟩, h_b2⟩, h_b3⟩
  rw [allRange_iff] at h_b1 h_b2 h_b3
  by_cases hn1 : n = 1
  · subst hn1
    have hinp2 : input < 2 := by simpa using hinp
    have hact0_i : Nat.testBit act0 (keyIdx8 false input) = true := by
      rw [keyIdx8_false]; exact low8_all_true h_a0f (by omega)
    obtain ⟨hh0, hev⟩ := (hinv k 0 false 0 input (by omega) (by decide) es eh (by simpa using hsub)).1 rfl hact0_i
    rw [keyIdx8_false] at hh0 hact0_i
    have hb1 := h_b1 input hinp2
    rw [hh0] at hb1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb1
    have hev_g : ev0.get input = some (k, es, eh) := by
      rw [buildArr16_get _ (by omega : input < 16)]
      have hb8 : Nat.ble 8 input = false := by interval_cases input <;> decide
      have hl7 : Nat.land input 7 = input := by interval_cases input <;> decide
      simp [hact0_i, hh0, hb8, hl7, hev]
    rw [hev_g] at hb1
    simp only [Nat.ble_eq] at hb1
    norm_num; omega
  · by_cases hn2 : n = 2
    · subst hn2
      have hinp4 : input < 4 := by simpa using hinp
      have hact0_i : Nat.testBit act0 (keyIdx8 false input) = true := by
        rw [keyIdx8_false]; exact low8_all_true h_a0f (by omega)
      obtain ⟨hh0, hev⟩ := (hinv k 0 false 0 input (by omega) (by decide) es eh (by simpa using hsub)).1 rfl hact0_i
      rw [keyIdx8_false] at hh0 hact0_i
      have hb2 := h_b2 input hinp4
      rw [hh0] at hb2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb2
      have hev_g : ev0.get input = some (k, es, eh) := by
        rw [buildArr16_get _ (by omega : input < 16)]
        have hb8 : Nat.ble 8 input = false := by interval_cases input <;> decide
        have hl7 : Nat.land input 7 = input := by interval_cases input <;> decide
        simp [hact0_i, hh0, hb8, hl7, hev]
      rw [hev_g] at hb2
      simp only [Nat.ble_eq] at hb2
      norm_num; omega
    · by_cases hn3 : n = 3
      · subst hn3
        have hinp8 : input < 8 := by simpa using hinp
        have hact0_i : Nat.testBit act0 (keyIdx8 false input) = true := by
          rw [keyIdx8_false]; exact low8_all_true h_a0f hinp8
        obtain ⟨hh0, hev⟩ := (hinv k 0 false 0 input hinp8 (by decide) es eh (by simpa using hsub)).1 rfl hact0_i
        rw [keyIdx8_false] at hh0 hact0_i
        have hb3 := ((Bool.and_eq_true _ _).mp (h_b3 input hinp8)).1
        rw [hh0] at hb3
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb3
        have hev_g : ev0.get input = some (k, es, eh) := by
          rw [buildArr16_get _ (by omega : input < 16)]
          have hb8 : Nat.ble 8 input = false := by interval_cases input <;> decide
          have hl7 : Nat.land input 7 = input := by interval_cases input <;> decide
          simp [hact0_i, hh0, hb8, hl7, hev]
        rw [hev_g] at hb3
        simp only [Nat.ble_eq] at hb3
        norm_num; omega
      · have hn4 : 4 ≤ n := by omega
        set m := n - 3
        have hm1 : 1 ≤ m := by omega
        have hq_lt : input / 8 < 2 ^ m := by
          have hpow : 2 ^ n = 8 * 2 ^ m := by rw [show n = m + 3 by omega, pow_add]; ring
          omega
        have hr8_lt : input % 8 < 8 := by omega
        have hinp_eq : 8 * (input / 8) + input % 8 = input := by omega
        rw [← hinp_eq] at hsub
        have hact1_i : Nat.testBit act1 (keyIdx8 false (input % 8)) = true := by
          rw [keyIdx8_false]; exact low8_all_true h_a1f hr8_lt
        obtain ⟨hr1_ok, _, ht_ok⟩ := (hinv k m false (input / 8) (input % 8) hr8_lt hq_lt es eh hsub).2 hm1 hact1_i
        rw [keyIdx8_false] at hr1_ok ht_ok
        have hb3_r1 := ((Bool.and_eq_true _ _).mp (h_b3 (input % 8) hr8_lt)).2
        set r8 := input % 8
        set rkMask := Nat.land (Nat.shiftRight r1 (16 * r8)) 0xffff
        cases hzf : Nat.beq rkMask 0 with
        | true =>
          have hfalse := mask_zero_testBit_false (eo := keyIdx8 es (eh % 8)) hzf
          rw [testBit_u16 _ _ _ (keyIdx8_lt (by omega)), hr1_ok] at hfalse; cases hfalse
        | false =>
          rw [hzf] at hb3_r1
          simp only [Bool.false_eq_true, ↓reduceIte] at hb3_r1
          rcases hsl_r : sl.get r8 with ⟨ar, br, qr, ur⟩
          unfold Tlin8Val at ht_ok
          rw [hsl_r] at hb3_r1 ht_ok
          dsimp only [] at ht_ok
          simp only [Bool.and_eq_true, Nat.ble_eq] at hb3_r1
          rcases hb3_r1 with ⟨⟨ht1, hq⟩, hu⟩
          by_cases hnlt5 : n < 5
          · simp only [hnlt5, ↓reduceIte]
            have : n = 4 := by omega
            subst this
            have hm_eq : m = 1 := rfl
            rw [hm_eq] at ht_ok; norm_num; omega
          · simp only [hnlt5, ↓reduceIte]
            obtain ⟨j, hm_j⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
            have hdom := r8_lin_le_exp j
            have hj7 : j + 7 = n + 2 := by omega
            have hmul := Nat.mul_le_mul_right (j + 2) hq
            rw [hm_j] at ht_ok
            rw [hj7] at hdom
            omega

def certR8_425 : ℕ := 0x100010100010100010100010100010100010100010100010100010300010500010700010100010300010100010100014000004010000010040000040100000100001000000100010000010000000000ffffffffff74
def certR8_441 : ℕ := 0x100010100010100010100010100010100010100010100010150020300010500010700010328010300010528010728018000004020000010080000040200000100408000004000400040080000400040ffffffffff74
def certR8_2205 : ℕ := 0x100010100010100010100010100010100010100010100011128020f28020300010d28020700010500010300010b28020080400000201000000804000002010000020002100000020002000201000002fffffffffffe
def certR8_2207 : ℕ := 0x100010100010100010100010100010100010100010100010100010100010300010100010700010500010300010100010080800000202000000808000002020000000000800000000080008008000000ffffffffff2e
def certR8_3427 : ℕ := 0x708110100010300010100010500010100010300010100010910110100010b10110100010700010100010900010100010420008040000020002000080400000240004000400010004000040040000100ffffffffffff
def certR8_3854 : ℕ := 0x100010300010100010500010100010300010100010508020100010900010100010700010100010d08020100010b08020040200000100004000402000001200480000200200002000800020002000200fffffffffefa

set_option maxHeartbeats 1000000 in
lemma ok_r8_all :
    (checkR8Lin 425 certR8_425 && checkR8Lin 441 certR8_441 &&
     checkR8Lin 2205 certR8_2205 && checkR8Lin 2207 certR8_2207 &&
     checkR8Lin 3427 certR8_3427 && checkR8Lin 3854 certR8_3854) = true := rfl

end V11R8Test


namespace V11Special8

open OMA.S_oeis_a393317
open V11SoundTest

def targetBound (n : ℕ) : ℕ :=
  if n < 5 then 2 * (n + 2) ^ 2 - 1 else 2 ^ (n + 2) - 3

-- ============================================================================
-- Part 0: Shared Bit-Length (bl), Popcount (ones), and Zero-Count (zh) Toolkit
-- ============================================================================

def bl : ℕ → ℕ
  | 0 => 0
  | n + 1 => bl ((n + 1) / 2) + 1

@[simp] lemma bl_zero : bl 0 = 0 := by unfold bl; rfl

lemma bl_succ (k : ℕ) : bl (k + 1) = bl ((k + 1) / 2) + 1 := by
  conv_lhs => unfold bl

lemma bl_pos {h : ℕ} (hh : 1 ≤ h) : bl h = bl (h / 2) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  exact bl_succ k

lemma bl_even_pos {q : ℕ} (hq : 1 ≤ q) : bl (2 * q) = bl q + 1 := by
  rw [bl_pos (by omega), show 2 * q / 2 = q by omega]

lemma bl_odd (q : ℕ) : bl (2 * q + 1) = bl q + 1 := by
  rw [bl_pos (by omega), show (2 * q + 1) / 2 = q by omega]

lemma bl_pos_iff {h : ℕ} : 1 ≤ bl h ↔ 1 ≤ h := by
  cases h with
  | zero => simp
  | succ k => rw [bl_succ]; omega

lemma bl_le_of_lt_pow : ∀ n h : ℕ, h < 2 ^ n → bl h ≤ n := by
  intro n
  induction n with
  | zero =>
    intro h hh
    have : h = 0 := by simpa using hh
    subst this; simp
  | succ n ih =>
    intro h hh
    by_cases h0 : h = 0
    · subst h0; simp
    · rw [bl_pos (by omega)]
      have hdiv : h / 2 < 2 ^ n := by rw [Nat.pow_succ] at hh; omega
      have := ih (h / 2) hdiv
      omega

def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => ones ((n + 1) / 2) + (n + 1) % 2

@[simp] lemma ones_zero : ones 0 = 0 := by unfold ones; rfl

lemma ones_succ (k : ℕ) : ones (k + 1) = ones ((k + 1) / 2) + (k + 1) % 2 := by
  conv_lhs => unfold ones

lemma ones_pos_eq {h : ℕ} (hh : 1 ≤ h) : ones h = ones (h / 2) + h % 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  exact ones_succ k

lemma ones_even (q : ℕ) : ones (2 * q) = ones q := by
  by_cases hq : q = 0
  · subst hq; simp
  · rw [ones_pos_eq (by omega), show 2 * q / 2 = q by omega, show 2 * q % 2 = 0 by omega]; omega

lemma ones_odd (q : ℕ) : ones (2 * q + 1) = ones q + 1 := by
  rw [ones_pos_eq (by omega), show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega]

lemma ones_pos : ∀ h : ℕ, 1 ≤ h → 1 ≤ ones h := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hh
    rw [ones_pos_eq hh]
    by_cases hp : h % 2 = 1
    · omega
    · have hdiv : 1 ≤ h / 2 := by omega
      have := ih (h / 2) (by omega) hdiv
      omega

lemma ones_le_bl : ∀ h : ℕ, ones h ≤ bl h := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hh : h = 0
    · subst hh; simp
    · rw [ones_pos_eq (by omega), bl_pos (by omega)]
      have := ih (h / 2) (by omega)
      omega

def zh (h : ℕ) : ℕ := bl h - ones h

@[simp] lemma zh_zero : zh 0 = 0 := by unfold zh; simp

lemma zh_odd (q : ℕ) : zh (2 * q + 1) = zh q := by
  unfold zh
  have := ones_le_bl q
  rw [bl_odd, ones_odd]; omega

lemma zh_even_pos {q : ℕ} (hq : 1 ≤ q) : zh (2 * q) = zh q + 1 := by
  unfold zh
  have := ones_le_bl q
  rw [bl_even_pos hq, ones_even]; omega

lemma zh_lt_bl {h : ℕ} (hh : 1 ≤ h) : zh h ≤ bl h - 1 := by
  unfold zh
  have := ones_pos h hh
  have := ones_le_bl h
  omega

lemma eq_two_pow_sub_one_of_zh_zero : ∀ h : ℕ, zh h = 0 → h = 2 ^ bl h - 1 := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hz
    by_cases h0 : h = 0
    · subst h0; simp
    · by_cases hev : h % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q := ⟨h / 2, by omega⟩
        have hq : 1 ≤ q := by omega
        rw [zh_even_pos hq] at hz; omega
      · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q + 1 := ⟨h / 2, by omega⟩
        rw [zh_odd] at hz
        have hq_eq := ih q (by omega) hz
        rw [bl_odd, Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ bl q := Nat.one_le_pow _ 2 (by decide)
        omega

lemma bl_zh_two_pow_sub_one : ∀ m : ℕ, bl (2 ^ m - 1) = m ∧ zh (2 ^ m - 1) = 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have heq : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
    rw [heq, bl_odd, zh_odd, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

lemma bl_1 : bl 1 = 1 := (bl_zh_two_pow_sub_one 1).1
lemma zh_1 : zh 1 = 0 := (bl_zh_two_pow_sub_one 1).2
lemma bl_7 : bl 7 = 3 := (bl_zh_two_pow_sub_one 3).1
lemma zh_7 : zh 7 = 0 := (bl_zh_two_pow_sub_one 3).2

-- Fast computable zh for trap predicates
def zhFastAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, h =>
    let q := Nat.shiftRight h 1
    if Nat.testBit h 0 then zhFastAux fuel q
    else if Nat.beq q 0 then 0 else zhFastAux fuel q + 1

lemma zhFastAux_eq : ∀ fuel h : ℕ, h < 2 ^ fuel → zhFastAux fuel h = zh h := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hh; have : h = 0 := by simpa using hh
    subst this; simp [zhFastAux]
  | succ f ih =>
    intro h hh
    cases h with
    | zero => simp [zhFastAux]
    | succ k =>
      change (let q := Nat.shiftRight (k + 1) 1
        if Nat.testBit (k + 1) 0 then zhFastAux f q
        else if Nat.beq q 0 then 0 else zhFastAux f q + 1) = zh (k + 1)
      rw [shiftRight_1, testBit_zero_eq]
      have hdiv : (k + 1) / 2 < 2 ^ f := by rw [Nat.pow_succ] at hh; omega
      by_cases hod : (k + 1) % 2 = 1
      · simp only [hod, decide_true, ↓reduceIte]
        have heq : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
        conv_rhs => rw [heq, zh_odd]
        exact ih _ hdiv
      · have hev : ¬ ((k + 1) % 2 = 1) := hod
        simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hqpos : 1 ≤ (k + 1) / 2 := by omega
        have hbq : Nat.beq ((k + 1) / 2) 0 = false := by
          rw [V11SoundTest.beq_eq_decide]; exact decide_eq_false (by omega)
        rw [hbq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : k + 1 = 2 * ((k + 1) / 2) := by omega
        conv_rhs => rw [heq, zh_even_pos hqpos]
        rw [ih _ hdiv]

-- ============================================================================
-- Part 1: Stack-Trap Rules 2574 and 2830 (Exact 1-Step Lyapunov Function)
-- ============================================================================

def countTrue : List Bool → ℕ
  | [] => 0
  | b :: L => b.toNat + countTrue L

lemma countTrue_le_len : ∀ L : List Bool, countTrue L ≤ L.length := by
  intro L
  induction L with
  | nil => simp [countTrue]
  | cons b L ih =>
    simp only [countTrue, List.length_cons]
    have : b.toNat ≤ 1 := by cases b <;> decide
    omega

def Vtrap (n : ℕ) (c : Config) : ℕ :=
  2 * n * (ones c.high - 1) +
  (if c.high % 2 = 0 then 2 * n - 1 - c.lower.length else countTrue c.lower + 1)

lemma step_2574_2830_shape {r : ℕ} (hr : r = 2574 ∨ r = 2830) (c : Config) :
    if c.high % 2 = 0 then
      ∃ ns w : Bool, step r c = some ⟨ns, w :: c.lower, c.high / 2⟩
    else
      ∃ ns : Bool, step r c = outward ns (2 * (c.high / 2)) c.lower := by
  rcases c with ⟨s, L, h⟩
  dsimp only []
  rw [step_eq_decodeFast, testBit_zero_eq]
  by_cases hev : h % 2 = 0
  · have hod : decide (h % 2 = 1) = false := decide_eq_false (by omega)
    rw [hod]; simp only [hev, ↓reduceIte]
    rcases hr with rfl | rfl
    · cases s
      · have hd : decodeStepFast 2574 false false = (false, false, false) := by decide
        rw [hd]; exact ⟨false, false, rfl⟩
      · have hd : decodeStepFast 2574 true false = (true, true, false) := by decide
        rw [hd]; exact ⟨true, true, rfl⟩
    · cases s
      · have hd : decodeStepFast 2830 false false = (true, false, false) := by decide
        rw [hd]; exact ⟨true, false, rfl⟩
      · have hd : decodeStepFast 2830 true false = (true, true, false) := by decide
        rw [hd]; exact ⟨true, true, rfl⟩
  · have hod : decide (h % 2 = 1) = true := decide_eq_true (by omega)
    rw [hod]; simp only [hev, ↓reduceIte]
    rcases hr with rfl | rfl
    · cases s
      · have hd : decodeStepFast 2574 false true = (true, false, true) := by decide
        rw [hd]; exact ⟨true, rfl⟩
      · have hd : decodeStepFast 2574 true true = (false, false, true) := by decide
        rw [hd]; exact ⟨false, rfl⟩
    · cases s
      · have hd : decodeStepFast 2830 false true = (true, false, true) := by decide
        rw [hd]; exact ⟨true, rfl⟩
      · have hd : decodeStepFast 2830 true true = (false, false, true) := by decide
        rw [hd]; exact ⟨false, rfl⟩

lemma no_halt_high_zero {r : ℕ} (hr : r = 2574 ∨ r = 2830) :
    ∀ k : ℕ, ∀ c : Config, c.high = 0 → ¬ Runs r c k none := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c hc0 hrun
    have hsh := step_2574_2830_shape hr c
    rw [hc0] at hsh
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div] at hsh
    obtain ⟨ns, w, hstep⟩ := hsh
    obtain ⟨t, rfl, hrt⟩ := runs_of_step_some_none hstep hrun
    exact ih t (by omega) _ rfl hrt

lemma runs_high_pos {r : ℕ} (hr : r = 2574 ∨ r = 2830) {c : Config} {k : ℕ}
    (hrun : Runs r c k none) : 1 ≤ c.high := by
  by_cases h0 : c.high = 0
  · exfalso; exact no_halt_high_zero hr k c h0 hrun
  · omega

lemma step_2574_2830_inv {r n : ℕ} (hr : r = 2574 ∨ r = 2830) (hn : 1 ≤ n)
    {c d : Config} (hstep : step r c = some d)
    (hc_pos : 1 ≤ c.high) (hd_pos : 1 ≤ d.high)
    (hfit : c.high * 2 ^ c.lower.length < 2 ^ n) :
    d.high * 2 ^ d.lower.length < 2 ^ n ∧ Vtrap n d + 1 ≤ Vtrap n c := by
  have hsh := step_2574_2830_shape hr c
  by_cases hev : c.high % 2 = 0
  · simp only [hev, ↓reduceIte] at hsh
    obtain ⟨ns, w, hs⟩ := hsh
    rw [hs] at hstep; injection hstep with hd; subst hd
    obtain ⟨q, hcq⟩ : ∃ q, c.high = 2 * q := ⟨c.high / 2, by omega⟩
    have hq_pos : 1 ≤ q := by omega
    have hdiv_eq : c.high / 2 = q := by omega
    have hd_fit : (c.high / 2) * 2 ^ (w :: c.lower).length < 2 ^ n := by
      simp only [List.length_cons, Nat.pow_succ]
      rw [hdiv_eq]
      calc q * (2 ^ c.lower.length * 2) = 2 * q * 2 ^ c.lower.length := by ring
        _ = c.high * 2 ^ c.lower.length := by rw [hcq]
        _ < 2 ^ n := hfit
    refine ⟨hd_fit, ?_⟩
    have hlen_lt : c.lower.length + 2 ≤ n := by
      by_contra hbad
      have hge : n ≤ c.lower.length + 1 := by omega
      have hp1 : 2 ^ n ≤ 2 ^ (c.lower.length + 1) := Nat.pow_le_pow_right (by decide) hge
      rw [Nat.pow_succ] at hp1
      have hp2 : 2 * 2 ^ c.lower.length ≤ c.high * 2 ^ c.lower.length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    unfold Vtrap
    simp only [hev, ↓reduceIte, List.length_cons]
    rw [hdiv_eq, hcq, ones_even]
    by_cases hq_ev : q % 2 = 0
    · simp only [hq_ev, ↓reduceIte]; omega
    · simp only [hq_ev, ↓reduceIte, countTrue]
      have hct := countTrue_le_len c.lower
      have hw1 : w.toNat ≤ 1 := by cases w <;> decide
      omega
  · simp only [hev, ↓reduceIte] at hsh
    obtain ⟨ns, hsh_out⟩ := hsh
    rw [hsh_out] at hstep
    cases hL : c.lower with
    | nil => rw [hL] at hstep; cases hstep
    | cons bit L' =>
      rw [hL] at hstep
      simp only [outward, Option.some.injEq] at hstep
      subst hstep
      obtain ⟨q, hcq⟩ : ∃ q, c.high = 2 * q + 1 := ⟨c.high / 2, by omega⟩
      have hdiv_eq : c.high / 2 = q := by omega
      have hbit_le : bit.toNat ≤ 1 := by cases bit <;> decide
      have hd_fit : (2 * (2 * (c.high / 2)) + bit.toNat) * 2 ^ L'.length < 2 ^ n := by
        rw [hL, List.length_cons, Nat.pow_succ] at hfit
        rw [hdiv_eq]; rw [hcq] at hfit
        have hle : 2 * (2 * q) + bit.toNat ≤ 2 * (2 * q + 1) := by omega
        calc (2 * (2 * q) + bit.toNat) * 2 ^ L'.length
            ≤ (2 * (2 * q + 1)) * 2 ^ L'.length := Nat.mul_le_mul_right _ hle
          _ = (2 * q + 1) * (2 ^ L'.length * 2) := by ring
          _ < 2 ^ n := hfit
      refine ⟨hd_fit, ?_⟩
      unfold Vtrap
      simp only [hev, ↓reduceIte]
      rw [hL, hdiv_eq, hcq, ones_odd, Nat.add_sub_cancel]
      cases bit with
      | false =>
        simp only [Bool.toNat_false, Nat.add_zero] at hd_pos ⊢
        have hq_pos : 1 ≤ q := by omega
        have h4q_ev : (2 * (2 * q)) % 2 = 0 := by omega
        have hones_4q : ones (2 * (2 * q)) = ones q := by rw [ones_even, ones_even]
        rw [hones_4q]
        simp only [h4q_ev, ↓reduceIte, countTrue, Bool.toNat_false, Nat.zero_add]
        have hq_ones : 1 ≤ ones q := ones_pos q hq_pos
        have hmul_eq : 2 * n * (ones q - 1) + 2 * n = 2 * n * ones q := by
          have : ones q - 1 + 1 = ones q := by omega
          calc 2 * n * (ones q - 1) + 2 * n = 2 * n * (ones q - 1 + 1) := by ring
            _ = 2 * n * ones q := by rw [this]
        omega
      | true =>
        simp only [Bool.toNat_true]
        have h4q_od : ¬ ((2 * (2 * q) + 1) % 2 = 0) := by omega
        have hones_4q1 : ones (2 * (2 * q) + 1) = ones q + 1 := by rw [ones_odd, ones_even]
        rw [hones_4q1, Nat.add_sub_cancel]
        simp only [h4q_od, ↓reduceIte, countTrue, Bool.toNat_true]
        omega

lemma vtrap_runs_bound {r n : ℕ} (hr : r = 2574 ∨ r = 2830) (hn : 1 ≤ n) :
    ∀ k : ℕ, ∀ c : Config, Runs r c k none → c.high * 2 ^ c.lower.length < 2 ^ n →
      k ≤ Vtrap n c := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c hrun hfit
    have hc_pos := runs_high_pos hr hrun
    cases hs : step r c with
    | none =>
      have hk := (runs_of_step_none hs hrun).1
      have hsh := step_2574_2830_shape hr c
      by_cases hev : c.high % 2 = 0
      · simp only [hev, ↓reduceIte] at hsh
        obtain ⟨ns, w, hsw⟩ := hsh; rw [hsw] at hs; cases hs
      · unfold Vtrap; simp only [hev, ↓reduceIte]; omega
    | some d =>
      obtain ⟨t, rfl, hrest⟩ := runs_of_step_some_none hs hrun
      have hd_pos := runs_high_pos hr hrest
      obtain ⟨hd_fit, hv_dec⟩ := step_2574_2830_inv hr hn hs hc_pos hd_pos hfit
      have hk_le := ih t (by omega) d hrest hd_fit
      omega

lemma two_n_sq_le_target (n : ℕ) (hn : 1 ≤ n) : 2 * n * n - 2 * n + 1 ≤ targetBound n := by
  unfold targetBound
  by_cases hlt : n < 5
  · simp only [hlt, ↓reduceIte]; interval_cases n <;> decide
  · simp only [hlt, ↓reduceIte]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
    have hdom : ∀ j : ℕ, 2 * (j + 5) * (j + 5) + 4 ≤ 2 ^ (j + 7) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        have hlin : ∀ m : ℕ, 4 * m + 22 ≤ 2 ^ (m + 7) := by
          intro m; induction m with
          | zero => decide
          | succ m ihm => rw [show m + 1 + 7 = (m + 7) + 1 by omega, Nat.pow_succ]; omega
        have hl := hlin j
        have hexp : 2 * (j + 1 + 5) * (j + 1 + 5) + 4 =
            (2 * (j + 5) * (j + 5) + 4) + (4 * j + 22) := by ring
        rw [hexp, show j + 1 + 7 = (j + 7) + 1 by omega, Nat.pow_succ]; omega
    have hd := hdom j
    rw [show j + 5 + 2 = j + 7 by omega]
    omega

lemma bound_2574_2830 {r n input k : ℕ} (hr : r = 2574 ∨ r = 2830)
    (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs r ⟨false, [], input⟩ k none) :
    k ≤ targetBound n := by
  have hinp_pos : 1 ≤ input := runs_high_pos hr hrun
  have hfit : input * 2 ^ ([] : List Bool).length < 2 ^ n := by simpa using hinp
  have hkv := vtrap_runs_bound hr hn k ⟨false, [], input⟩ hrun hfit
  have hbl : bl input ≤ n := bl_le_of_lt_pow n input hinp
  have hones_bl : ones input ≤ bl input := ones_le_bl input
  have htarg := two_n_sq_le_target n hn
  unfold Vtrap at hkv
  simp only [List.length_nil, countTrue] at hkv
  by_cases hev : input % 2 = 0
  · simp only [hev, ↓reduceIte] at hkv
    obtain ⟨q, rfl⟩ : ∃ q, input = 2 * q := ⟨input / 2, by omega⟩
    have hq_pos : 1 ≤ q := by omega
    have hones_lt : ones (2 * q) ≤ n - 1 := by
      have := ones_le_bl q
      have := bl_even_pos hq_pos
      rw [ones_even]; omega
    have hmul : 2 * n * (ones (2 * q) - 1) ≤ 2 * n * (n - 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * n * (n - 2) + (2 * n - 1) ≤ 2 * n * n - 2 * n + 1 := by
      by_cases hn1 : n = 1
      · subst hn1; omega
      · have hsub : n - 2 + 2 = n := by omega
        have heq : 2 * n * (n - 2) + 4 * n = 2 * n * n := by
          calc 2 * n * (n - 2) + 4 * n = 2 * n * (n - 2 + 2) := by ring
            _ = 2 * n * n := by rw [hsub]
        omega
    omega
  · simp only [hev, ↓reduceIte] at hkv
    have hmul : 2 * n * (ones input - 1) ≤ 2 * n * (n - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have heq : 2 * n * (n - 1) + 2 * n = 2 * n * n := by
      have hsub : n - 1 + 1 = n := by omega
      calc 2 * n * (n - 1) + 2 * n = 2 * n * (n - 1 + 1) := by ring
        _ = 2 * n * n := by rw [hsub]
    omega

-- ============================================================================
-- Part 2: Shared B-State Lemma for 1507 & 3555, and Complete Proof of 3555
-- ============================================================================

lemma subRun_1507_3555_B {r : ℕ} (hr : r = 1507 ∨ r = 3555) :
    ∀ h : ℕ,
      (zh h = 0 → SubRun r true h (2 * bl h + 1) (decide (bl h % 2 = 1)) (2 ^ (bl h + 1) - 1)) ∧
      (1 ≤ zh h → ∃ k es eh, SubRun r true h k es eh ∧
        k ≤ 2 * bl h - 1 ∧ 1 ≤ eh ∧ bl eh = bl h ∧ zh eh = zh h - 1) := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have hd_f0 : decodeStepFast r true false = (false, true, true) := by
      rcases hr with rfl | rfl <;> decide
    have hd_a0 : decodeStepFast r false false = (true, true, true) := by
      rcases hr with rfl | rfl <;> decide
    have hd_b1 : decodeStepFast r true true = (true, false, false) := by
      rcases hr with rfl | rfl <;> decide
    by_cases hev : h % 2 = 0
    · have htb : Nat.testBit h 0 = false := by rw [testBit_zero_eq]; exact decide_eq_false (by omega)
      have hout : SubRun r true h 1 false (h + 1) := by
        have hs := subRun_outF (h := h) (by rw [htb]; exact hd_f0)
        have hval : 2 * (h / 2) + true.toNat = h + 1 := by simp; omega
        rw [hval] at hs; exact hs
      constructor
      · intro hz0
        by_cases h0 : h = 0
        · subst h0; simpa using hout
        · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q := ⟨h / 2, by omega⟩
          rw [zh_even_pos (by omega)] at hz0; omega
      · intro hz1
        obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q := ⟨h / 2, by omega⟩
        have hq : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hz1
          · exact hqp
        refine ⟨1, false, 2 * q + 1, hout, ?_, by omega, ?_, ?_⟩
        · rw [bl_even_pos hq]; omega
        · rw [bl_odd, bl_even_pos hq]
        · rw [zh_odd, zh_even_pos hq]; omega
    · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q + 1 := ⟨h / 2, by omega⟩
      have htb : Nat.testBit (2 * q + 1) 0 = true := by rw [testBit_zero_eq]; exact decide_eq_true (by omega)
      have hdiv : (2 * q + 1) / 2 = q := by omega
      have step2 : ∀ es1 eh1, SubRun r es1 (2 * eh1) 1 (!es1) (2 * eh1 + 1) := by
        intro es1 eh1
        have htb2 : Nat.testBit (2 * eh1) 0 = false := by rw [testBit_zero_eq]; exact decide_eq_false (by omega)
        have hv : 2 * (2 * eh1 / 2) + true.toNat = 2 * eh1 + 1 := by simp
        cases es1
        · have hs := subRun_outF (h := 2 * eh1) (by rw [htb2]; exact hd_a0)
          rw [hv] at hs; exact hs
        · have hs := subRun_outF (h := 2 * eh1) (by rw [htb2]; exact hd_f0)
          rw [hv] at hs; exact hs
      constructor
      · intro hz0
        rw [zh_odd] at hz0
        have hsub1 := (ih q (by omega)).1 hz0
        have hcomb := subRun_inF (h := 2 * q + 1) (by rw [htb]; exact hd_b1)
          (by simpa [hdiv] using hsub1) (by simpa using step2 (decide (bl q % 2 = 1)) (2 ^ (bl q + 1) - 1))
        rw [bl_odd]
        have htime : 1 + (2 * bl q + 1) + 1 = 2 * (bl q + 1) + 1 := by omega
        have hst : (!decide (bl q % 2 = 1)) = decide ((bl q + 1) % 2 = 1) := by
          by_cases hp : bl q % 2 = 1
          · have hp2 : (bl q + 1) % 2 = 0 := by omega
            simp [hp, hp2]
          · have hp2 : (bl q + 1) % 2 = 1 := by omega
            simp [hp, hp2]
        have hp1 : 1 ≤ 2 ^ (bl q + 1) := Nat.one_le_pow _ 2 (by decide)
        have heh : 2 * (2 ^ (bl q + 1) - 1) + 1 = 2 ^ (bl q + 1 + 1) - 1 := by rw [Nat.pow_succ]; omega
        rw [htime, hst, heh] at hcomb
        exact hcomb
      · intro hz1
        rw [zh_odd] at hz1
        obtain ⟨k₁, es₁, eh₁, hsub1, hk1, heh1_pos, hbl1, hzh1⟩ := (ih q (by omega)).2 hz1
        have hcomb := subRun_inF (h := 2 * q + 1) (by rw [htb]; exact hd_b1)
          (by simpa [hdiv] using hsub1) (by simpa using step2 es₁ eh₁)
        refine ⟨1 + k₁ + 1, !es₁, 2 * eh₁ + 1, hcomb, ?_, by omega, ?_, ?_⟩
        · have hq_pos : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp at hz1
            · exact hqp
          have := bl_pos_iff.mpr hq_pos
          rw [bl_odd]; omega
        · rw [bl_odd, bl_odd, hbl1]
        · rw [zh_odd, zh_odd, hzh1]

lemma subRun_3555_bound :
    ∀ k : ℕ, ∀ s : Bool, ∀ h : ℕ, ∀ es : Bool, ∀ eh : ℕ,
      SubRun 3555 s h k es eh →
        (zh h = 0 → zh eh = 0 ∧ bl eh ≤ bl h + 3 ∧ k ≤ 6 * bl h + 7) ∧
        (1 ≤ zh h → k ≤ 2 * bl h * zh h + 6 * bl h + 7) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s h es eh hsub
    cases s
    · -- s = false (state A)
      have hinv := subRun_invF hsub
      by_cases hev : h % 2 = 0
      · have htb : Nat.testBit h 0 = false := by rw [testBit_zero_eq]; exact decide_eq_false (by omega)
        have hd : decodeStepFast 3555 false false = (true, true, true) := by decide
        rw [htb, hd] at hinv
        simp only [↓reduceIte] at hinv
        rcases hinv with ⟨rfl, rfl, rfl⟩
        constructor
        · intro hz0
          by_cases h0 : h = 0
          · subst h0
            simp only [Nat.zero_div, Nat.mul_zero, Bool.toNat_true, Nat.zero_add, bl_1, zh_1, bl_zero]
            exact ⟨trivial, by decide, by decide⟩
          · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q := ⟨h / 2, by omega⟩
            rw [zh_even_pos (by omega)] at hz0; omega
        · intro _; omega
      · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q + 1 := ⟨h / 2, by omega⟩
        have htb : Nat.testBit (2 * q + 1) 0 = true := by rw [testBit_zero_eq]; exact decide_eq_true (by omega)
        have hd : decodeStepFast 3555 false true = (true, true, false) := by decide
        rw [htb, hd, show (2 * q + 1) / 2 = q by omega] at hinv
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true] at hinv
        obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
        have hk1_pos := subRun_pos hsub₁
        have hk2_pos := subRun_pos hsub₂
        have hb_lem := subRun_1507_3555_B (Or.inr rfl) q
        constructor
        · intro hz0
          rw [zh_odd] at hz0
          obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₁ (hb_lem.1 hz0)
          have hp1 : 1 ≤ 2 ^ (bl q + 1) := Nat.one_le_pow _ 2 (by decide)
          have harg2 : 2 * (2 ^ (bl q + 1) - 1) + 1 = 2 ^ (bl q + 2) - 1 := by
            rw [show bl q + 2 = (bl q + 1) + 1 by omega, Nat.pow_succ]; omega
          rw [harg2] at hsub₂
          by_cases hpar : bl q % 2 = 1
          · simp only [hpar, decide_true] at hsub₂
            have hb2 := (subRun_1507_3555_B (Or.inr rfl) (2 ^ (bl q + 2) - 1)).1 (bl_zh_two_pow_sub_one _).2
            obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₂ hb2
            rw [(bl_zh_two_pow_sub_one (bl q + 2)).1, (bl_zh_two_pow_sub_one (bl q + 2 + 1)).1,
                (bl_zh_two_pow_sub_one (bl q + 2 + 1)).2, bl_odd]
            exact ⟨rfl, by omega, by omega⟩
          · simp only [hpar, decide_false] at hsub₂
            have hinv2 := subRun_invF hsub₂
            have h2_odd : (2 ^ (bl q + 2) - 1) = 2 * (2 ^ (bl q + 1) - 1) + 1 := harg2.symm
            have htb2 : Nat.testBit (2 ^ (bl q + 2) - 1) 0 = true := by
              rw [h2_odd, testBit_zero_eq]; exact decide_eq_true (by omega)
            have hdiv2 : (2 ^ (bl q + 2) - 1) / 2 = 2 ^ (bl q + 1) - 1 := by omega
            rw [htb2, hd, hdiv2] at hinv2
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true] at hinv2
            obtain ⟨u₁, us₁, uh₁, u₂, rfl, hu₁, hu₂⟩ := hinv2
            have hb_mid := (subRun_1507_3555_B (Or.inr rfl) (2 ^ (bl q + 1) - 1)).1 (bl_zh_two_pow_sub_one _).2
            obtain ⟨rfl, rfl, rfl⟩ := subRun_det hu₁ hb_mid
            rw [(bl_zh_two_pow_sub_one (bl q + 1)).1] at hu₂ ⊢
            have hpar1 : (bl q + 1) % 2 = 1 := by omega
            simp only [hpar1, decide_true] at hu₂
            have hp2 : 1 ≤ 2 ^ (bl q + 2) := Nat.one_le_pow _ 2 (by decide)
            have harg3 : 2 * (2 ^ (bl q + 1 + 1) - 1) + 1 = 2 ^ (bl q + 3) - 1 := by
              change 2 * (2 ^ (bl q + 2) - 1) + 1 = 2 ^ ((bl q + 2) + 1) - 1
              rw [Nat.pow_succ]; omega
            rw [harg3] at hu₂
            have hb_top := (subRun_1507_3555_B (Or.inr rfl) (2 ^ (bl q + 3) - 1)).1 (bl_zh_two_pow_sub_one _).2
            obtain ⟨rfl, rfl, rfl⟩ := subRun_det hu₂ hb_top
            rw [(bl_zh_two_pow_sub_one (bl q + 3)).1, (bl_zh_two_pow_sub_one (bl q + 3 + 1)).1,
                (bl_zh_two_pow_sub_one (bl q + 3 + 1)).2, bl_odd]
            exact ⟨rfl, by omega, by omega⟩
        · intro hz1
          rw [zh_odd] at hz1 ⊢
          obtain ⟨k1', es1', eh1', hsub1', hk1', heh1_pos, hbl1, hzh1⟩ := hb_lem.2 hz1
          obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₁ hsub1'
          have hq_pos : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp at hz1
            · exact hqp
          have hblq_pos : 1 ≤ bl q := bl_pos_iff.mpr hq_pos
          have hbl_arg2 : bl (2 * eh₁ + 1) = bl q + 1 := by rw [bl_odd, hbl1]
          have hzh_arg2 : zh (2 * eh₁ + 1) = zh q - 1 := by rw [zh_odd, hzh1]
          have ih2 := ih k₂ (by omega) es₁ (2 * eh₁ + 1) es eh hsub₂
          rw [bl_odd]
          by_cases hza0 : zh q - 1 = 0
          · have hk2 := (ih2.1 (by omega)).2.2
            rw [hbl_arg2] at hk2
            have hm1 := Nat.le_mul_of_pos_right (2 * (bl q + 1)) hz1
            omega
          · have hk2 := ih2.2 (by omega)
            rw [hbl_arg2, hzh_arg2] at hk2
            have hexp : 2 * (bl q + 1) * (zh q - 1) + 2 * (bl q + 1) = 2 * (bl q + 1) * zh q := by
              have hsub_z : zh q - 1 + 1 = zh q := by omega
              calc 2 * (bl q + 1) * (zh q - 1) + 2 * (bl q + 1)
                  = 2 * (bl q + 1) * (zh q - 1 + 1) := by ring
                _ = 2 * (bl q + 1) * zh q := by rw [hsub_z]
            omega
    · -- s = true (state B)
      have hb_lem := subRun_1507_3555_B (Or.inr rfl) h
      constructor
      · intro hz0
        obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub (hb_lem.1 hz0)
        rw [(bl_zh_two_pow_sub_one (bl h + 1)).1, (bl_zh_two_pow_sub_one (bl h + 1)).2]
        exact ⟨rfl, by omega, by omega⟩
      · intro hz1
        obtain ⟨k', es', eh', hs', hk', _, _, _⟩ := hb_lem.2 hz1
        obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub hs'
        omega

lemma bound_3555 {n input k : ℕ} (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs 3555 ⟨false, [], input⟩ k none) :
    k ≤ targetBound n := by
  obtain ⟨es, eh, hsub⟩ := runs_none_to_subRun hrun
  have hb := subRun_3555_bound k false input es eh hsub
  have hbl : bl input ≤ n := bl_le_of_lt_pow n input hinp
  have hk_quad : k ≤ 2 * n * (n - 1) + 6 * n + 7 := by
    by_cases hz0 : zh input = 0
    · have hk := (hb.1 hz0).2.2; omega
    · have hk := hb.2 (by omega)
      have hinp_pos : 1 ≤ input := by
        rcases Nat.eq_zero_or_pos input with rfl | hip
        · simp at hz0
        · exact hip
      have hzh : zh input ≤ n - 1 := by have := zh_lt_bl hinp_pos; omega
      have hm1 : 2 * bl input * zh input ≤ 2 * n * (n - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hbl) hzh
      omega
  unfold targetBound
  by_cases hlt : n < 5
  · simp only [hlt, ↓reduceIte]; interval_cases n <;> omega
  · simp only [hlt, ↓reduceIte]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
    have hdom : ∀ j : ℕ, 2 * (j + 5) * (j + 4) + 6 * (j + 5) + 10 ≤ 2 ^ (j + 7) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        have hlin : ∀ m : ℕ, 4 * m + 26 ≤ 2 ^ (m + 7) := by
          intro m; induction m with
          | zero => decide
          | succ m ihm => rw [show m + 1 + 7 = (m + 7) + 1 by omega, Nat.pow_succ]; omega
        have hl := hlin j
        have hexp : 2 * (j + 1 + 5) * (j + 1 + 4) + 6 * (j + 1 + 5) + 10 =
            (2 * (j + 5) * (j + 4) + 6 * (j + 5) + 10) + (4 * j + 26) := by ring
        rw [hexp, show j + 1 + 7 = (j + 7) + 1 by omega, Nat.pow_succ]; omega
    have hd := hdom j
    simp only [show j + 5 - 1 = j + 4 by omega, show j + 5 + 2 = j + 7 by omega] at hk_quad ⊢
    omega

-- ============================================================================
-- Part 3: Low-Depth Binary-Tree Bounded-or-Trap Checker for n <= 8
-- ============================================================================

def stepFast (rule : ℕ) (c : Config) : Option Config :=
  let (ns, w, isOut) := decodeStepFast rule c.stateB (Nat.testBit c.high 0)
  if isOut then outward ns (2 * (Nat.shiftRight c.high 1) + w.toNat) c.lower
  else some ⟨ns, w :: c.lower, Nat.shiftRight c.high 1⟩

lemma stepFast_eq_step (rule : ℕ) (c : Config) : stepFast rule c = step rule c := by
  rcases c with ⟨s, L, h⟩
  unfold stepFast
  rw [step_eq_decodeFast, shiftRight_1]

def runBoundedTrap : ℕ → ℕ → ℕ → (Config → Bool) → Config → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, bnd, rule, trap, c =>
    if trap c then true
    else
      match stepFast rule c with
      | none => Nat.ble 1 bnd
      | some d =>
        if Nat.beq bnd 0 then false
        else runBoundedTrap fuel (bnd - 1) rule trap d

lemma runBoundedTrap_sound {rule : ℕ} {trap : Config → Bool}
    (htrap : ∀ c t, trap c = true → ¬ Runs rule c t none) :
    ∀ fuel bnd c k, runBoundedTrap fuel bnd rule trap c = true →
      Runs rule c k none → k ≤ bnd := by
  intro fuel
  induction fuel with
  | zero => intros _ _ _ h _; cases h
  | succ f ih =>
    intro bnd c k hchk hrun
    unfold runBoundedTrap at hchk
    cases htc : trap c with
    | true => exfalso; exact htrap c k htc hrun
    | false =>
      rw [htc] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases hsf : stepFast rule c with
      | none =>
        rw [hsf] at hchk
        simp only [Nat.ble_eq] at hchk
        rw [stepFast_eq_step] at hsf
        have hk := (runs_of_step_none hsf hrun).1
        omega
      | some d =>
        rw [hsf] at hchk
        dsimp only [] at hchk
        cases hb0 : Nat.beq bnd 0 with
        | true => rw [hb0] at hchk; simp at hchk
        | false =>
          rw [hb0] at hchk
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          have hb_pos : 1 ≤ bnd := by
            rw [V11SoundTest.beq_eq_decide] at hb0
            have : ¬ (bnd = 0) := of_decide_eq_false hb0
            omega
          rw [stepFast_eq_step] at hsf
          obtain ⟨t, rfl, hrt⟩ := runs_of_step_some_none hsf hrun
          have := ih (bnd - 1) d t hchk hrt
          omega

def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2 d lo f && allPow2 d (lo + Nat.shiftLeft 1 d) f

lemma allPow2_iff (f : ℕ → Bool) :
    ∀ d lo, allPow2 d lo f = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  intro d
  induction d with
  | zero =>
    intro lo h x hlo hhi
    have hx : x = lo := by omega
    subst hx; exact h
  | succ d ih =>
    intro lo h x hlo hhi
    simp only [allPow2, Bool.and_eq_true, shiftLeft_1] at h
    by_cases hmid : x < lo + 2 ^ d
    · exact ih lo h.1 x hlo hmid
    · apply ih (lo + 2 ^ d) h.2 x (by omega)
      rw [Nat.pow_succ] at hhi; omega

def targetBoundFast (n : ℕ) : ℕ :=
  if Nat.ble 5 n then Nat.shiftLeft 1 (n + 2) - 3
  else 2 * (n + 2) * (n + 2) - 1

lemma targetBoundFast_eq (n : ℕ) : targetBoundFast n = targetBound n := by
  unfold targetBoundFast targetBound
  rw [ble_eq_decide, shiftLeft_1]
  by_cases h : n < 5
  · have h5 : ¬ (5 ≤ n) := by omega
    simp [h, h5]; ring_nf
  · have h5 : 5 ≤ n := by omega
    simp [h, h5]

def checkSmallN8 (rule : ℕ) (trap : Config → Bool) : Bool :=
  allRange 8 fun idx =>
    let n := idx + 1
    let bnd := targetBoundFast n
    allPow2 n 0 fun inp =>
      runBoundedTrap 160 bnd rule trap ⟨false, [], inp⟩

lemma checkSmallN8_sound {rule : ℕ} {trap : Config → Bool}
    (htrap : ∀ c t, trap c = true → ¬ Runs rule c t none)
    (hchk : checkSmallN8 rule trap = true)
    {n input k : ℕ} (hn1 : 0 < n) (hn8 : n ≤ 8) (hinp : input < 2 ^ n)
    (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ targetBound n := by
  rw [checkSmallN8, allRange_iff] at hchk
  have h1 := hchk (n - 1) (by omega)
  simp only [show n - 1 + 1 = n by omega] at h1
  have h2 := allPow2_iff _ n 0 h1 input (Nat.zero_le _) (by simpa using hinp)
  rw [targetBoundFast_eq] at h2
  exact runBoundedTrap_sound htrap 160 (targetBound n) ⟨false, [], input⟩ k h2 hrun

-- ============================================================================
-- Part 4: Rule 1507 (Trap Proof + Exact Two-Regime Bound + n <= 8 Check)
-- ============================================================================

lemma no_subRun_1507_all_ones :
    ∀ k : ℕ, ∀ m : ℕ, 2 ≤ m → ∀ es eh, ¬ SubRun 1507 false (2 ^ m - 1) k es eh := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hm es eh hsub
    have hp1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by decide)
    have h2m : 2 ^ m - 1 = 2 * (2 ^ (m - 1) - 1) + 1 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]
      omega
    have hinv := subRun_invF hsub
    have htb : Nat.testBit (2 ^ m - 1) 0 = true := by
      rw [h2m, testBit_zero_eq]; exact decide_eq_true (by omega)
    have hd : decodeStepFast 1507 false true = (false, true, false) := by decide
    have hdiv : (2 ^ m - 1) / 2 = 2 ^ (m - 1) - 1 := by omega
    rw [htb, hd, hdiv] at hinv
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true] at hinv
    obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
    have hk1_pos := subRun_pos hsub₁
    have hk2_pos := subRun_pos hsub₂
    by_cases hm3 : 3 ≤ m
    · exact ih k₁ (by omega) (m - 1) (by omega) es₁ eh₁ hsub₁
    · have hm2 : m = 2 := by omega
      subst hm2
      have hev1 : evalSubFuel 10 1507 false 1 = some (7, false, 7) := rfl
      obtain ⟨rfl, rfl, rfl⟩ := subRun_det (by simpa using hsub₁) (evalSubFuel_sound 10 1507 false 1 7 false 7 hev1)
      exact ih k₂ (by omega) 4 (by decide) es eh (by simpa using hsub₂)

def trap1507 (c : Config) : Bool :=
  (!c.stateB) && Nat.ble 3 c.high && Nat.ble (c.high + 1) 65536 && Nat.beq (zhFastAux 16 c.high) 0

lemma trap1507_sound : ∀ c t, trap1507 c = true → ¬ Runs 1507 c t none := by
  intro c t htr hrun
  rcases c with ⟨s, L, h⟩
  simp only [trap1507, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at htr
  rcases htr with ⟨⟨⟨rfl, hh3⟩, hh_lim⟩, hzf⟩
  have hlt16 : h < 2 ^ 16 := by norm_num; omega
  rw [V11SoundTest.beq_eq_decide, zhFastAux_eq 16 h hlt16] at hzf
  have hz0 : zh h = 0 := of_decide_eq_true hzf
  have hpow := eq_two_pow_sub_one_of_zh_zero h hz0
  have hbl2 : 2 ≤ bl h := by
    by_contra hlt2
    have : bl h = 0 ∨ bl h = 1 := by omega
    rcases this with hb0 | hb1
    · rw [hb0] at hpow; omega
    · rw [hb1] at hpow; omega
  obtain ⟨k₁, es₁, eh₁, hsub₁, _⟩ := runs_none_decomp t hrun
  rw [hpow] at hsub₁
  exact no_subRun_1507_all_ones k₁ (bl h) hbl2 es₁ eh₁ hsub₁

def R1507 (b : ℕ) : ℕ := 2 * b * b + 6 * b + 7

lemma subRun_1507_inv :
    ∀ k : ℕ, ∀ s : Bool, ∀ h : ℕ, ∀ es : Bool, ∀ eh : ℕ,
      SubRun 1507 s h k es eh →
        1 ≤ eh ∧ zh eh ≤ zh h ∧ bl eh ≤ 2 * bl h + 1 ∧
        (1 ≤ zh eh → bl eh = bl h ∧ zh eh ≤ zh h - 1 ∧ k ≤ 2 * bl h * (zh h - zh eh)) ∧
        (zh eh = 0 → k ≤ R1507 (bl h) * zh h + R1507 (bl h)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s h es eh hsub
    cases s
    · -- s = false (state A)
      have hinv := subRun_invF hsub
      by_cases hev : h % 2 = 0
      · have htb : Nat.testBit h 0 = false := by rw [testBit_zero_eq]; exact decide_eq_false (by omega)
        have hd : decodeStepFast 1507 false false = (true, true, true) := by decide
        rw [htb, hd] at hinv
        simp only [↓reduceIte] at hinv
        rcases hinv with ⟨rfl, rfl, rfl⟩
        have hval : 2 * (h / 2) + true.toNat = h + 1 := by simp; omega
        rw [hval]
        by_cases h0 : h = 0
        · subst h0
          simp only [Nat.zero_add, bl_1, zh_1, bl_zero, zh_zero, R1507]
          exact ⟨by decide, le_rfl, by decide, by intro hb; omega, by intro _; decide⟩
        · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q := ⟨h / 2, by omega⟩
          have hq : 1 ≤ q := by omega
          have hbl_eq : bl (2 * q + 1) = bl (2 * q) := by rw [bl_odd, bl_even_pos hq]
          have hzh_eq : zh (2 * q + 1) = zh (2 * q) - 1 := by rw [zh_odd, zh_even_pos hq]; omega
          have hzh_pos : 1 ≤ zh (2 * q) := by rw [zh_even_pos hq]; omega
          have hbl_pos : 1 ≤ bl (2 * q) := by rw [bl_even_pos hq]; omega
          refine ⟨by omega, by omega, by omega, ?_, ?_⟩
          · intro hzo
            refine ⟨hbl_eq, hzh_eq.le, ?_⟩
            have hd1 : zh (2 * q) - zh (2 * q + 1) = 1 := by omega
            rw [hd1]; omega
          · intro _; unfold R1507; omega
      · -- h = 2 * q + 1
        obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q + 1 := ⟨h / 2, by omega⟩
        by_cases hq0 : q = 0
        · subst hq0
          have hev1 : evalSubFuel 10 1507 false 1 = some (7, false, 7) := rfl
          obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub (evalSubFuel_sound 10 1507 false 1 7 false 7 hev1)
          simp only [Nat.mul_zero, Nat.zero_add, bl_7, zh_7, bl_1, zh_1, R1507]
          exact ⟨by decide, le_rfl, by decide, by intro hb; omega, by intro _; decide⟩
        · have hq_pos : 1 ≤ q := by omega
          have htb : Nat.testBit (2 * q + 1) 0 = true := by rw [testBit_zero_eq]; exact decide_eq_true (by omega)
          have hd : decodeStepFast 1507 false true = (false, true, false) := by decide
          rw [htb, hd, show (2 * q + 1) / 2 = q by omega] at hinv
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true] at hinv
          obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
          have hk1_pos := subRun_pos hsub₁
          have hk2_pos := subRun_pos hsub₂
          obtain ⟨heh1_pos, hzh1_le, hbl1_le, h1_pos, h1_zero⟩ := ih k₁ (by omega) false q es₁ eh₁ hsub₁
          obtain ⟨heh_pos, hzh2_le, hbl2_le, h2_pos, h2_zero⟩ := ih k₂ (by omega) es₁ (2 * eh₁ + 1) es eh hsub₂
          rw [zh_odd] at hzh2_le h2_pos h2_zero
          have hb_eq : bl (2 * q + 1) = bl q + 1 := bl_odd q
          have hz_eq : zh (2 * q + 1) = zh q := zh_odd q
          rw [hb_eq, hz_eq]
          have hblq_pos : 1 ≤ bl q := bl_pos_iff.mpr hq_pos
          cases es₁
          · have hz1_pos : 1 ≤ zh eh₁ := by
              by_contra hz1_0
              have hz0 : zh (2 * eh₁ + 1) = 0 := by rw [zh_odd]; omega
              have hp := eq_two_pow_sub_one_of_zh_zero (2 * eh₁ + 1) hz0
              have hbm2 : 2 ≤ bl (2 * eh₁ + 1) := by
                rw [bl_odd]; have := bl_pos_iff.mpr heh1_pos; omega
              rw [hp] at hsub₂
              exact no_subRun_1507_all_ones k₂ (bl (2 * eh₁ + 1)) hbm2 es eh hsub₂
            obtain ⟨hbl1_eq, hzh1_dec, hk1_lin⟩ := h1_pos hz1_pos
            have hbl_arg2 : bl (2 * eh₁ + 1) = bl q + 1 := by rw [bl_odd, hbl1_eq]
            rw [hbl_arg2] at hbl2_le h2_pos h2_zero
            refine ⟨heh_pos, by omega, hbl2_le, ?_, ?_⟩
            · intro hzo
              obtain ⟨hbl2_eq, hzh2_dec, hk2_lin⟩ := h2_pos hzo
              refine ⟨hbl2_eq, by omega, ?_⟩
              have hd_pos : 1 ≤ zh q - zh eh₁ := by omega
              have hstep1 : 1 + 2 * bl q * (zh q - zh eh₁) ≤ 2 * (bl q + 1) * (zh q - zh eh₁) := by
                have hexp : 2 * (bl q + 1) * (zh q - zh eh₁) =
                    2 * bl q * (zh q - zh eh₁) + 2 * (zh q - zh eh₁) := by ring
                omega
              have hsum : 2 * (bl q + 1) * (zh q - zh eh₁) + 2 * (bl q + 1) * (zh eh₁ - zh eh) =
                  2 * (bl q + 1) * (zh q - zh eh) := by
                have h_sub : (zh q - zh eh₁) + (zh eh₁ - zh eh) = zh q - zh eh := by omega
                rw [← Nat.mul_add, h_sub]
              omega
            · intro hzo0
              have hk2_z := h2_zero hzo0
              have hd_pos : 1 ≤ zh q - zh eh₁ := by omega
              have hR_ge : 1 + 2 * bl q ≤ R1507 (bl q + 1) := by unfold R1507; omega
              have hstep1 : 1 + 2 * bl q * (zh q - zh eh₁) ≤ R1507 (bl q + 1) * (zh q - zh eh₁) := by
                have hm := Nat.mul_le_mul_right (zh q - zh eh₁) hR_ge
                have h1 : 1 + 2 * bl q * (zh q - zh eh₁) ≤ (1 + 2 * bl q) * (zh q - zh eh₁) := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                omega
              have hsum : R1507 (bl q + 1) * (zh q - zh eh₁) + R1507 (bl q + 1) * zh eh₁ =
                  R1507 (bl q + 1) * zh q := by
                have h_sub : (zh q - zh eh₁) + zh eh₁ = zh q := by omega
                rw [← Nat.mul_add, h_sub]
              omega
          · have hb_lem2 := subRun_1507_3555_B (Or.inl rfl) (2 * eh₁ + 1)
            have hbl_out : bl eh ≤ 2 * (bl q + 1) + 1 := by
              by_cases hz1_0 : zh eh₁ = 0
              · have hb2 := hb_lem2.1 (by rw [zh_odd]; exact hz1_0)
                obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₂ hb2
                rw [(bl_zh_two_pow_sub_one (bl (2 * eh₁ + 1) + 1)).1, bl_odd]; omega
              · obtain ⟨_, _, _, hs2, _, _, hbl2_b, _⟩ := hb_lem2.2 (by rw [zh_odd]; omega)
                obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₂ hs2
                rw [hbl2_b, bl_odd]; omega
            refine ⟨heh_pos, by omega, hbl_out, ?_, ?_⟩
            · intro hzo
              have hz1_ge2 : 2 ≤ zh eh₁ := by
                by_cases hz1_0 : zh eh₁ = 0
                · obtain ⟨_, _, rfl⟩ := subRun_det hsub₂ (hb_lem2.1 (by rw [zh_odd]; exact hz1_0))
                  rw [(bl_zh_two_pow_sub_one _).2] at hzo; omega
                · obtain ⟨_, _, _, hs2, _, _, _, hzh2_b⟩ := hb_lem2.2 (by rw [zh_odd]; omega)
                  obtain ⟨_, _, rfl⟩ := subRun_det hsub₂ hs2
                  rw [zh_odd] at hzh2_b; omega
              obtain ⟨hbl1_eq, hzh1_dec, hk1_lin⟩ := h1_pos (by omega)
              obtain ⟨k2', es2', eh2', hs2, hk2_b, _, hbl2_b, hzh2_b⟩ := hb_lem2.2 (by rw [zh_odd]; omega)
              obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₂ hs2
              rw [bl_odd, hbl1_eq] at hbl2_b hk2_b
              rw [zh_odd] at hzh2_b
              refine ⟨hbl2_b, by omega, ?_⟩
              have hexp : 2 * (bl q + 1) * (zh q - zh eh) =
                  2 * (bl q + 1) * (zh q - zh eh₁) + 2 * (bl q + 1) := by
                have h_sub : (zh q - zh eh₁) + 1 = zh q - zh eh := by omega
                calc 2 * (bl q + 1) * (zh q - zh eh)
                    = 2 * (bl q + 1) * ((zh q - zh eh₁) + 1) := by rw [h_sub]
                  _ = 2 * (bl q + 1) * (zh q - zh eh₁) + 2 * (bl q + 1) := by ring
              have hm : 2 * bl q * (zh q - zh eh₁) ≤ 2 * (bl q + 1) * (zh q - zh eh₁) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            · intro hzo0
              by_cases hz1_0 : zh eh₁ = 0
              · have hk1_z := h1_zero hz1_0
                obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₂ (hb_lem2.1 (by rw [zh_odd]; exact hz1_0))
                have hbl_a2 : bl (2 * eh₁ + 1) ≤ 2 * bl q + 2 := by rw [bl_odd]; omega
                have hR_le : R1507 (bl q) ≤ R1507 (bl q + 1) := by
                  unfold R1507
                  have hexp : 2 * (bl q + 1) * (bl q + 1) + 6 * (bl q + 1) + 7 =
                      (2 * bl q * bl q + 6 * bl q + 7) + (4 * bl q + 8) := by ring
                  omega
                have hR_mul : R1507 (bl q) * zh q ≤ R1507 (bl q + 1) * zh q := Nat.mul_le_mul_right _ hR_le
                have hR_step : 1 + R1507 (bl q) + (2 * (2 * bl q + 2) + 1) ≤ R1507 (bl q + 1) := by
                  unfold R1507
                  have hexp : 2 * (bl q + 1) * (bl q + 1) + 6 * (bl q + 1) + 7 =
                      (2 * bl q * bl q + 6 * bl q + 7) + (4 * bl q + 8) := by ring
                  omega
                omega
              · obtain ⟨hbl1_eq, hzh1_dec, hk1_lin⟩ := h1_pos (by omega)
                obtain ⟨k2', es2', eh2', hs2, hk2_b, _, _, hzh2_b⟩ := hb_lem2.2 (by rw [zh_odd]; omega)
                obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub₂ hs2
                rw [bl_odd, hbl1_eq] at hk2_b
                rw [zh_odd] at hzh2_b
                have hz1_eq1 : zh eh₁ = 1 := by omega
                rw [hz1_eq1] at hk1_lin
                have hR_ge : 2 * bl q ≤ R1507 (bl q + 1) := by unfold R1507; omega
                have hm : 2 * bl q * (zh q - 1) ≤ R1507 (bl q + 1) * (zh q - 1) :=
                  Nat.mul_le_mul_right _ hR_ge
                have hR_2b : 2 * (bl q + 1) ≤ R1507 (bl q + 1) := by unfold R1507; omega
                have hsum : R1507 (bl q + 1) * (zh q - 1) + R1507 (bl q + 1) = R1507 (bl q + 1) * zh q := by
                  have hs_z : zh q - 1 + 1 = zh q := by omega
                  calc R1507 (bl q + 1) * (zh q - 1) + R1507 (bl q + 1)
                      = R1507 (bl q + 1) * (zh q - 1 + 1) := by ring
                    _ = R1507 (bl q + 1) * zh q := by rw [hs_z]
                omega
    · -- s = true (state B)
      have hb_lem := subRun_1507_3555_B (Or.inl rfl) h
      by_cases hz0 : zh h = 0
      · obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub (hb_lem.1 hz0)
        rw [(bl_zh_two_pow_sub_one (bl h + 1)).1, (bl_zh_two_pow_sub_one (bl h + 1)).2, hz0]
        have hp1 : 1 ≤ 2 ^ (bl h + 1) := Nat.one_le_pow _ 2 (by decide)
        refine ⟨by omega, le_rfl, by omega, by intro hbad; omega, ?_⟩
        intro _; unfold R1507; omega
      · obtain ⟨k', es', eh', hs', hk', heh_pos, hbl_eq, hzh_eq⟩ := hb_lem.2 (by omega)
        obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub hs'
        refine ⟨heh_pos, by omega, by omega, ?_, ?_⟩
        · intro _
          have hd1 : zh h - zh eh = 1 := by omega
          rw [hd1]; exact ⟨hbl_eq, by omega, by omega⟩
        · intro _; unfold R1507; omega

set_option maxHeartbeats 1000000 in
lemma ok_small8_1507 : checkSmallN8 1507 trap1507 = true := rfl

lemma cubic_1507_le_exp : ∀ j : ℕ, (2 * (j + 9) * (j + 9) + 6 * (j + 9) + 7) * (j + 9) + 3 ≤ 2 ^ (j + 11) := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    have hquad : ∀ m : ℕ, 6 * m * m + 126 * m + 663 ≤ 2 ^ (m + 11) := by
      intro m; induction m with
      | zero => decide
      | succ m ihm =>
        have hlin : ∀ t : ℕ, 12 * t + 132 ≤ 2 ^ (t + 11) := by
          intro t; induction t with
          | zero => decide
          | succ t iht => rw [show t + 1 + 11 = (t + 11) + 1 by omega, Nat.pow_succ]; omega
        have hl := hlin m
        have hexp : 6 * (m + 1) * (m + 1) + 126 * (m + 1) + 663 =
            (6 * m * m + 126 * m + 663) + (12 * m + 132) := by ring
        rw [hexp, show m + 1 + 11 = (m + 11) + 1 by omega, Nat.pow_succ]; omega
    have hq := hquad j
    have hexp : (2 * (j + 1 + 9) * (j + 1 + 9) + 6 * (j + 1 + 9) + 7) * (j + 1 + 9) + 3 =
        ((2 * (j + 9) * (j + 9) + 6 * (j + 9) + 7) * (j + 9) + 3) + (6 * j * j + 126 * j + 663) := by ring
    rw [hexp, show j + 1 + 11 = (j + 11) + 1 by omega, Nat.pow_succ]; omega

lemma bound_1507 {n input k : ℕ} (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs 1507 ⟨false, [], input⟩ k none) :
    k ≤ targetBound n := by
  by_cases hn8 : n ≤ 8
  · exact checkSmallN8_sound trap1507_sound ok_small8_1507 hn hn8 hinp hrun
  · obtain ⟨es, eh, hsub⟩ := runs_none_to_subRun hrun
    obtain ⟨_, _, _, h_pos, h_zero⟩ := subRun_1507_inv k false input es eh hsub
    have hbl : bl input ≤ n := bl_le_of_lt_pow n input hinp
    have hzh : zh input ≤ n - 1 := by
      by_cases hi0 : input = 0
      · subst hi0; simp
      · have := zh_lt_bl (by omega : 1 ≤ input); omega
    have hk_cub : k ≤ R1507 n * n := by
      have hR_le : R1507 (bl input) ≤ R1507 n := by
        unfold R1507
        have := Nat.mul_le_mul hbl hbl
        have : 2 * (bl input * bl input) ≤ 2 * (n * n) := Nat.mul_le_mul_left 2 this
        have e1 : 2 * bl input * bl input = 2 * (bl input * bl input) := by ring
        have e2 : 2 * n * n = 2 * (n * n) := by ring
        omega
      by_cases hzo : zh eh = 0
      · have hk0 := h_zero hzo
        have hm1 : R1507 (bl input) * zh input ≤ R1507 n * (n - 1) := Nat.mul_le_mul hR_le hzh
        have heq : R1507 n * (n - 1) + R1507 n = R1507 n * n := by
          have hs : n - 1 + 1 = n := by omega
          calc R1507 n * (n - 1) + R1507 n = R1507 n * (n - 1 + 1) := by ring
            _ = R1507 n * n := by rw [hs]
        omega
      · obtain ⟨_, _, hk1⟩ := h_pos (by omega)
        have h2n_le : 2 * bl input ≤ R1507 n := by unfold R1507; omega
        have hd_le : zh input - zh eh ≤ n := by omega
        exact le_trans hk1 (Nat.mul_le_mul h2n_le hd_le)
    unfold targetBound
    have hnlt5 : ¬ (n < 5) := by omega
    simp only [hnlt5, ↓reduceIte]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have hdom := cubic_1507_le_exp j
    unfold R1507 at hk_cub
    rw [show j + 9 + 2 = j + 11 by omega]; omega

-- ============================================================================
-- Part 5: Quadruple [2183, 2246, 2242, 2439] (Unified Parameterized Proof!)
-- ============================================================================

structure QuadSpec (r : ℕ) (eso ns0 : Bool) : Prop where
  out_eso : decodeStepFast r eso false = (eso, true, true)
  in_neso : decodeStepFast r (!eso) false = (ns0, true, false)
  in_f1 : decodeStepFast r false true = (true, false, false)
  in_t1 : decodeStepFast r true true = (false, false, false)
  base_neso0 : ∀ k es eh, SubRun r (!eso) 0 k es eh → es = eso ∧ eh = 7 ∧ k = 7

lemma quad_2183 : QuadSpec 2183 true false where
  out_eso := by decide
  in_neso := by decide
  in_f1 := by decide
  in_t1 := by decide
  base_neso0 := by
    have hno : ∀ k : ℕ, ∀ es eh, ¬ SubRun 2183 false 0 k es eh := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro es eh hsub
        have hinv := subRun_invF hsub
        have hd : decodeStepFast 2183 false false = (false, true, false) := by decide
        rw [show Nat.testBit 0 0 = false by rfl, hd] at hinv
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_div] at hinv
        obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
        have := subRun_pos hsub₂
        exact ih k₁ (by omega) es₁ eh₁ hsub₁
    intro k es eh hsub
    exact False.elim (hno k es eh (by simpa using hsub))

lemma quad_2246 : QuadSpec 2246 false true where
  out_eso := by decide
  in_neso := by decide
  in_f1 := by decide
  in_t1 := by decide
  base_neso0 := by
    have hno : ∀ k : ℕ, ∀ es eh, ¬ SubRun 2246 true 0 k es eh := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro es eh hsub
        have hinv := subRun_invF hsub
        have hd : decodeStepFast 2246 true false = (true, true, false) := by decide
        rw [show Nat.testBit 0 0 = false by rfl, hd] at hinv
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_div] at hinv
        obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
        have := subRun_pos hsub₂
        exact ih k₁ (by omega) es₁ eh₁ hsub₁
    intro k es eh hsub
    exact False.elim (hno k es eh (by simpa using hsub))

lemma quad_2242 : QuadSpec 2242 false false where
  out_eso := by decide
  in_neso := by decide
  in_f1 := by decide
  in_t1 := by decide
  base_neso0 := by
    intro k es eh hsub
    have hev : evalSubFuel 10 2242 true 0 = some (7, false, 7) := rfl
    obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub (evalSubFuel_sound 10 2242 true 0 7 false 7 hev)
    exact ⟨rfl, rfl, rfl⟩

lemma quad_2439 : QuadSpec 2439 true true where
  out_eso := by decide
  in_neso := by decide
  in_f1 := by decide
  in_t1 := by decide
  base_neso0 := by
    intro k es eh hsub
    have hev : evalSubFuel 10 2439 false 0 = some (7, true, 7) := rfl
    obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub (evalSubFuel_sound 10 2439 false 0 7 true 7 hev)
    exact ⟨rfl, rfl, rfl⟩

def phiQ (x : ℕ) : ℕ := bl x + 7 * zh x

lemma quad_subRun_inv {r : ℕ} {eso ns0 : Bool} (hq_spec : QuadSpec r eso ns0) :
    ∀ k : ℕ, ∀ s : Bool, ∀ h : ℕ, ∀ es : Bool, ∀ eh : ℕ,
      SubRun r s h k es eh →
        es = eso ∧ 1 ≤ eh ∧
        (zh h = 0 → zh eh = 0 ∧ bl eh ≤ bl h + 3 ∧ k ≤ 2 * bl h + 7) ∧
        (1 ≤ zh h → zh eh ≤ zh h - 1 ∧ phiQ eh ≤ phiQ h ∧
          k ≤ (2 * phiQ h + 25) * (zh h - zh eh) + 2 * bl h + 7) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s h es eh hsub
    have hout_even : ∀ q : ℕ, SubRun r eso (2 * q) 1 eso (2 * q + 1) := by
      intro q
      have htb : Nat.testBit (2 * q) 0 = false := by rw [testBit_zero_eq]; exact decide_eq_false (by omega)
      have hv : 2 * (2 * q / 2) + true.toNat = 2 * q + 1 := by simp
      have hs := subRun_outF (h := 2 * q) (by rw [htb]; exact hq_spec.out_eso)
      rw [hv] at hs; exact hs
    by_cases hev : h % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q := ⟨h / 2, by omega⟩
      by_cases hs_eso : s = eso
      · subst hs_eso
        obtain ⟨rfl, rfl, rfl⟩ := subRun_det hsub (hout_even q)
        refine ⟨rfl, by omega, ?_, ?_⟩
        · intro hz0
          by_cases hq0 : q = 0
          · subst hq0
            simp only [Nat.mul_zero, Nat.zero_add, bl_1, zh_1, bl_zero]
            exact ⟨trivial, by decide, by decide⟩
          · rw [zh_even_pos (by omega)] at hz0; omega
        · intro hz1
          have hq : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp at hz1
            · exact hqp
          have hbl_eq : bl (2 * q + 1) = bl (2 * q) := by rw [bl_odd, bl_even_pos hq]
          have hzh_eq : zh (2 * q + 1) = zh (2 * q) - 1 := by rw [zh_odd, zh_even_pos hq]; omega
          refine ⟨hzh_eq.le, ?_, by omega⟩
          unfold phiQ; omega
      · have hs_neso : s = !eso := by cases s <;> cases eso <;> simp_all
        subst hs_neso
        by_cases hq0 : q = 0
        · subst hq0
          obtain ⟨rfl, rfl, rfl⟩ := hq_spec.base_neso0 k es eh (by simpa using hsub)
          simp only [Nat.mul_zero, bl_7, zh_7, bl_zero, zh_zero]
          exact ⟨trivial, by decide, fun _ => ⟨trivial, by decide, by decide⟩, fun hb => by omega⟩
        · have hq_pos : 1 ≤ q := by omega
          have hinv := subRun_invF hsub
          have htb : Nat.testBit (2 * q) 0 = false := by rw [testBit_zero_eq]; exact decide_eq_false (by omega)
          rw [htb, hq_spec.in_neso, show 2 * q / 2 = q by omega] at hinv
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true] at hinv
          obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
          have hk1_pos := subRun_pos hsub₁
          have hk2_pos := subRun_pos hsub₂
          obtain ⟨hes1_eq, heh1_pos, h1_z0, h1_z1⟩ := ih k₁ (by omega) ns0 q es₁ eh₁ hsub₁
          rw [hes1_eq] at hsub₂
          obtain ⟨hes_eq, heh_pos, h2_z0, h2_z1⟩ := ih k₂ (by omega) eso (2 * eh₁ + 1) es eh hsub₂
          have hzh_h : zh (2 * q) = zh q + 1 := zh_even_pos hq_pos
          have hbl_h : bl (2 * q) = bl q + 1 := bl_even_pos hq_pos
          have hphi_h : phiQ (2 * q) = phiQ q + 8 := by unfold phiQ; omega
          refine ⟨hes_eq, heh_pos, by intro hz0; omega, ?_⟩
          intro _
          by_cases hzq0 : zh q = 0
          · obtain ⟨hz1_0, hbl1, hk1⟩ := h1_z0 hzq0
            have hza2 : zh (2 * eh₁ + 1) = 0 := by rw [zh_odd]; exact hz1_0
            obtain ⟨hz2_0, hbl2, hk2⟩ := h2_z0 hza2
            rw [bl_odd] at hbl2 hk2
            refine ⟨by omega, ?_, ?_⟩
            · unfold phiQ at hphi_h ⊢; omega
            · have hd1 : zh (2 * q) - zh eh = 1 := by omega
              rw [hd1]; unfold phiQ at hphi_h ⊢; omega
          · obtain ⟨hzh1_dec, hphi1_le, hk1⟩ := h1_z1 (by omega)
            have hphi_a2 : phiQ (2 * eh₁ + 1) = phiQ eh₁ + 1 := by
              unfold phiQ; rw [bl_odd, zh_odd]; omega
            have hbl_a2_le : bl (2 * eh₁ + 1) ≤ phiQ (2 * q) - 7 := by
              have : bl (2 * eh₁ + 1) ≤ phiQ (2 * eh₁ + 1) := by unfold phiQ; omega
              omega
            by_cases hza2 : zh eh₁ = 0
            · obtain ⟨hz2_0, hbl2, hk2⟩ := h2_z0 (by rw [zh_odd]; exact hza2)
              refine ⟨by omega, ?_, ?_⟩
              · have hp2 : phiQ eh = bl eh := by unfold phiQ; rw [hz2_0]; omega
                omega
              · have hm1 : (2 * phiQ q + 25) * (zh q - 0) ≤ (2 * phiQ (2 * q) + 25) * zh q :=
                  Nat.mul_le_mul_right _ (by omega)
                have hexp : (2 * phiQ (2 * q) + 25) * (zh q + 1) =
                    (2 * phiQ (2 * q) + 25) * zh q + (2 * phiQ (2 * q) + 25) := by ring
                rw [hza2] at hk1
                rw [hz2_0, hzh_h, Nat.sub_zero, hexp]
                omega
            · obtain ⟨hzh2_dec, hphi2_le, hk2⟩ := h2_z1 (by rw [zh_odd]; omega)
              rw [zh_odd] at hzh2_dec hk2
              refine ⟨by omega, by omega, ?_⟩
              have hm1 : (2 * phiQ q + 25) * (zh q - zh eh₁) ≤ (2 * phiQ (2 * q) + 25) * (zh q - zh eh₁) :=
                Nat.mul_le_mul_right _ (by omega)
              have hm2 : (2 * phiQ (2 * eh₁ + 1) + 25) * (zh eh₁ - zh eh) ≤
                  (2 * phiQ (2 * q) + 25) * (zh eh₁ - zh eh) :=
                Nat.mul_le_mul_right _ (by omega)
              have hsplit : zh (2 * q) - zh eh = (zh q - zh eh₁) + (zh eh₁ - zh eh) + 1 := by omega
              have hexp : (2 * phiQ (2 * q) + 25) * ((zh q - zh eh₁) + (zh eh₁ - zh eh) + 1) =
                  (2 * phiQ (2 * q) + 25) * (zh q - zh eh₁) +
                  (2 * phiQ (2 * q) + 25) * (zh eh₁ - zh eh) +
                  (2 * phiQ (2 * q) + 25) := by ring
              rw [hsplit, hexp]
              omega
    · obtain ⟨q, rfl⟩ : ∃ q, h = 2 * q + 1 := ⟨h / 2, by omega⟩
      have hinv := subRun_invF hsub
      have htb : Nat.testBit (2 * q + 1) 0 = true := by rw [testBit_zero_eq]; exact decide_eq_true (by omega)
      have hd_s1 : decodeStepFast r s true = (!s, false, false) := by
        cases s
        · exact hq_spec.in_f1
        · exact hq_spec.in_t1
      rw [htb, hd_s1, show (2 * q + 1) / 2 = q by omega] at hinv
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] at hinv
      obtain ⟨k₁, es₁, eh₁, k₂, rfl, hsub₁, hsub₂⟩ := hinv
      have hk1_pos := subRun_pos hsub₁
      have hk2_pos := subRun_pos hsub₂
      obtain ⟨hes1_eq, heh1_pos, h1_z0, h1_z1⟩ := ih k₁ (by omega) (!s) q es₁ eh₁ hsub₁
      rw [hes1_eq] at hsub₂
      obtain ⟨rfl, hes_eq, rfl⟩ := subRun_det hsub₂ (hout_even eh₁)
      rw [bl_odd, zh_odd, bl_odd, zh_odd]
      refine ⟨hes_eq, by omega, ?_, ?_⟩
      · intro hz0
        obtain ⟨hz1_0, hbl1, hk1⟩ := h1_z0 hz0
        exact ⟨hz1_0, by omega, by omega⟩
      · intro hz1
        obtain ⟨hzh1_dec, hphi1_le, hk1⟩ := h1_z1 hz1
        have hphi_eq1 : phiQ (2 * eh₁ + 1) = phiQ eh₁ + 1 := by unfold phiQ; rw [bl_odd, zh_odd]; omega
        have hphi_eqq : phiQ (2 * q + 1) = phiQ q + 1 := by unfold phiQ; rw [bl_odd, zh_odd]; omega
        refine ⟨hzh1_dec, by omega, ?_⟩
        have hm1 : (2 * phiQ q + 25) * (zh q - zh eh₁) ≤ (2 * phiQ (2 * q + 1) + 25) * (zh q - zh eh₁) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

lemma quad_poly_le_exp : ∀ j : ℕ, (16 * (j + 9) + 11) * (j + 8) + 2 * (j + 9) + 7 + 3 ≤ 2 ^ (j + 11) := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    have hlin : ∀ m : ℕ, 32 * m + 301 ≤ 2 ^ (m + 11) := by
      intro m; induction m with
      | zero => decide
      | succ m ihm => rw [show m + 1 + 11 = (m + 11) + 1 by omega, Nat.pow_succ]; omega
    have hl := hlin j
    have hexp : (16 * (j + 1 + 9) + 11) * (j + 1 + 8) + 2 * (j + 1 + 9) + 7 + 3 =
        ((16 * (j + 9) + 11) * (j + 8) + 2 * (j + 9) + 7 + 3) + (32 * j + 301) := by ring
    rw [hexp, show j + 1 + 11 = (j + 11) + 1 by omega, Nat.pow_succ]; omega

lemma quad_bound_n9 {r : ℕ} {eso ns0 : Bool} (hq : QuadSpec r eso ns0)
    {n input k : ℕ} (hn9 : 9 ≤ n) (hinp : input < 2 ^ n)
    (hrun : Runs r ⟨false, [], input⟩ k none) :
    k ≤ targetBound n := by
  obtain ⟨es, eh, hsub⟩ := runs_none_to_subRun hrun
  obtain ⟨_, _, hz0_b, hz1_b⟩ := quad_subRun_inv hq k false input es eh hsub
  have hbl : bl input ≤ n := bl_le_of_lt_pow n input hinp
  have hk_le : k ≤ (16 * n + 11) * (n - 1) + 2 * n + 7 := by
    by_cases hz0 : zh input = 0
    · obtain ⟨_, _, hk0⟩ := hz0_b hz0; omega
    · obtain ⟨_, _, hk1⟩ := hz1_b (by omega)
      have hinp_pos : 1 ≤ input := by
        rcases Nat.eq_zero_or_pos input with rfl | hip
        · simp at hz0
        · exact hip
      have hzh : zh input ≤ n - 1 := by have := zh_lt_bl hinp_pos; omega
      have hphi_le : 2 * phiQ input + 25 ≤ 16 * n + 11 := by unfold phiQ; omega
      have hd_le : zh input - zh eh ≤ n - 1 := by omega
      have hm := Nat.mul_le_mul hphi_le hd_le
      omega
  unfold targetBound
  have hnlt5 : ¬ (n < 5) := by omega
  simp only [hnlt5, ↓reduceIte]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
  have hdom := quad_poly_le_exp j
  simp only [show j + 9 - 1 = j + 8 by omega, show j + 9 + 2 = j + 11 by omega] at hk_le ⊢
  omega

def trap2183 (c : Config) : Bool := (!c.stateB) && Nat.beq c.high 0
def trap2246 (c : Config) : Bool := c.stateB && Nat.beq c.high 0
def trapNone (_ : Config) : Bool := false

lemma trap2183_sound : ∀ c t, trap2183 c = true → ¬ Runs 2183 c t none := by
  intro c
  have h0 : ∀ t : ℕ, ∀ L : List Bool, ¬ Runs 2183 ⟨false, L, 0⟩ t none := by
    intro t; induction t with
    | zero => intro L hr; have := runs_pos hr; omega
    | succ t ih =>
      intro L hr
      have hd : decodeStepFast 2183 false (Nat.testBit 0 0) = (false, true, false) := by decide
      have hs : step 2183 ⟨false, L, 0⟩ = some ⟨false, true :: L, 0⟩ := by
        rw [step_eq_decodeFast, hd]; rfl
      obtain ⟨t', heq, hrt⟩ := runs_of_step_some_none hs hr
      have ht_eq : t' = t := by omega
      exact ih (true :: L) (ht_eq ▸ hrt)
  intro t htr hrun
  rcases c with ⟨s, L, h⟩
  simp only [trap2183, Bool.and_eq_true, Bool.not_eq_true', V11SoundTest.beq_eq_decide] at htr
  rcases htr with ⟨rfl, hh⟩
  have rfl_h : h = 0 := of_decide_eq_true hh
  subst rfl_h
  exact h0 t L hrun

lemma trap2246_sound : ∀ c t, trap2246 c = true → ¬ Runs 2246 c t none := by
  intro c
  have h0 : ∀ t : ℕ, ∀ L : List Bool, ¬ Runs 2246 ⟨true, L, 0⟩ t none := by
    intro t; induction t with
    | zero => intro L hr; have := runs_pos hr; omega
    | succ t ih =>
      intro L hr
      have hd : decodeStepFast 2246 true (Nat.testBit 0 0) = (true, true, false) := by decide
      have hs : step 2246 ⟨true, L, 0⟩ = some ⟨true, true :: L, 0⟩ := by
        rw [step_eq_decodeFast, hd]; rfl
      obtain ⟨t', heq, hrt⟩ := runs_of_step_some_none hs hr
      have ht_eq : t' = t := by omega
      exact ih (true :: L) (ht_eq ▸ hrt)
  intro t htr hrun
  rcases c with ⟨s, L, h⟩
  simp only [trap2246, Bool.and_eq_true, V11SoundTest.beq_eq_decide] at htr
  rcases htr with ⟨rfl, hh⟩
  have rfl_h : h = 0 := of_decide_eq_true hh
  subst rfl_h
  exact h0 t L hrun

lemma trapNone_sound {r : ℕ} : ∀ c t, trapNone c = true → ¬ Runs r c t none := by
  intro _ _ h; cases h

set_option maxHeartbeats 1000000 in
lemma ok_small8_quad :
    (checkSmallN8 2183 trap2183 && checkSmallN8 2246 trap2246 &&
     checkSmallN8 2242 trapNone && checkSmallN8 2439 trapNone) = true := rfl

lemma bound_2183 {n input k : ℕ} (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs 2183 ⟨false, [], input⟩ k none) : k ≤ targetBound n := by
  by_cases hn8 : n ≤ 8
  · have hok : checkSmallN8 2183 trap2183 = true := by
      have h := ok_small8_quad; simp only [Bool.and_eq_true] at h; exact h.1.1.1
    exact checkSmallN8_sound trap2183_sound hok hn hn8 hinp hrun
  · exact quad_bound_n9 quad_2183 (by omega) hinp hrun

lemma bound_2246 {n input k : ℕ} (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs 2246 ⟨false, [], input⟩ k none) : k ≤ targetBound n := by
  by_cases hn8 : n ≤ 8
  · have hok : checkSmallN8 2246 trap2246 = true := by
      have h := ok_small8_quad; simp only [Bool.and_eq_true] at h; exact h.1.1.2
    exact checkSmallN8_sound trap2246_sound hok hn hn8 hinp hrun
  · exact quad_bound_n9 quad_2246 (by omega) hinp hrun

lemma bound_2242 {n input k : ℕ} (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs 2242 ⟨false, [], input⟩ k none) : k ≤ targetBound n := by
  by_cases hn8 : n ≤ 8
  · have hok : checkSmallN8 2242 trapNone = true := by
      have h := ok_small8_quad; simp only [Bool.and_eq_true] at h; exact h.1.2
    exact checkSmallN8_sound trapNone_sound hok hn hn8 hinp hrun
  · exact quad_bound_n9 quad_2242 (by omega) hinp hrun

lemma bound_2439 {n input k : ℕ} (hn : 0 < n) (hinp : input < 2 ^ n)
    (hrun : Runs 2439 ⟨false, [], input⟩ k none) : k ≤ targetBound n := by
  by_cases hn8 : n ≤ 8
  · have hok : checkSmallN8 2439 trapNone = true := by
      have h := ok_small8_quad; simp only [Bool.and_eq_true] at h; exact h.2
    exact checkSmallN8_sound trapNone_sound hok hn hn8 hinp hrun
  · exact quad_bound_n9 quad_2439 (by omega) hinp hrun

end V11Special8

namespace V11Trees

open OMA.S_oeis_a393317
open V11SoundTest
open V11A393317
open V11R8Test
open V11Special8

def isSkippedRule (r : ℕ) : Bool :=
  Nat.beq r 378 || Nat.beq r 1351 || Nat.beq r 1447 ||
  Nat.beq r 425 || Nat.beq r 441 || Nat.beq r 2205 || Nat.beq r 2207 || Nat.beq r 3427 || Nat.beq r 3854 ||
  Nat.beq r 2574 || Nat.beq r 2830 || Nat.beq r 1507 || Nat.beq r 3555 || Nat.beq r 2183 || Nat.beq r 2246 || Nat.beq r 2242 || Nat.beq r 2439

def checkCert (rule cert : ℕ) : Bool :=
  let mode := Nat.land cert 3
  if Nat.beq mode 0 then isSkippedRule rule
  else if Nat.beq mode 1 then checkPoly rule cert
  else if Nat.beq mode 2 then checkExp rule cert
  else false

abbrev checkTree : ℕ → ℕ → CTree → Bool := checkTreeWith checkCert

private def k0 : ℕ := 0x3c3c01
private def k1 : ℕ := 0x3fffc01
private def k2 : ℕ := 0x1410006000000003000018000000000000000041004043c3c3d
private def k3 : ℕ := 0x1410046000000003000018000000000000000202020083c3c3d
private def k4 : ℕ := 0x100004003c3c29
private def k5 : ℕ := 0x101004043c3c3d
private def k6 : ℕ := 0x60000300000000182000c00000000100404043c3c39
private def k7 : ℕ := 0x102004083c3c3d
private def k8 : ℕ := 0x110004403c3c3d
private def k9 : ℕ := 0x120004803c3c3d
private def k10 : ℕ := 0x1000043c3c15
private def k11 : ℕ := 0x2000083c3c15
private def k12 : ℕ := 0x200008003c3c29
private def k13 : ℕ := 0x201008043c3c3d
private def k14 : ℕ := 0x60000300000000182000c00000000202008203c3c39
private def k15 : ℕ := 0x202008083c3c3d
private def k16 : ℕ := 0x210008403c3c3d
private def k17 : ℕ := 0x220008803c3c3d
private def k18 : ℕ := 0x1001040043c3c3d
private def k19 : ℕ := 0x1002040083c3c3d
private def k20 : ℕ := 0x1010040403c3c3d
private def k21 : ℕ := 0x1020040803c3c3d
private def k22 : ℕ := 0x2001080043c3c3d
private def k23 : ℕ := 0x2002080083c3c3d
private def k24 : ℕ := 0x2010080403c3c3d
private def k25 : ℕ := 0x2020080803c3c3d
private def k26 : ℕ := 0x10000400000003fffd41
private def k27 : ℕ := 0x20000800000003fffd41
private def k28 : ℕ := 0x1000040000000003fffe81
private def k29 : ℕ := 0x2000080000000003fffe81
private def k30 : ℕ := 0x1000043fffc15
private def k31 : ℕ := 0x200008003fffc29
private def k32 : ℕ := 0x2000083fffc15
private def k33 : ℕ := 0x100004003fffc29
private def k34 : ℕ := 0x10000403fffc29
private def k35 : ℕ := 0x20000803fffc29
private def k36 : ℕ := 0x100007fffc15
private def k37 : ℕ := 0x20000bfffc15
private def k38 : ℕ := 0x20000813d3c15
private def k39 : ℕ := 0x20000823e3c15
private def k40 : ℕ := 0x1000040007c7c29
private def k41 : ℕ := 0x100004000bcbc29
private def k42 : ℕ := 0x10000400000000003fffe81
private def k43 : ℕ := 0x20000800000000003fffe81
private def k44 : ℕ := 0x100004000000003fffd41
private def k45 : ℕ := 0x200008000000003fffd41
private def k46 : ℕ := 0x1010040400000003ffffc1
private def k47 : ℕ := 0x1020040800000003ffffc1
private def k48 : ℕ := 0x2010080400000003ffffc1
private def k49 : ℕ := 0x2020080800000003ffffc1
private def k50 : ℕ := 0x10000407c7c15
private def k51 : ℕ := 0x1410006000000003000018000000000000004450004407c7c7d
private def k52 : ℕ := 0x1410006000000003000018000000000000009090008407c7c7d
private def k53 : ℕ := 0x1410006000000003000018000000000000040410040407c7c7d
private def k54 : ℕ := 0x1410006000000003000018000000002000082010080417d7d7d
private def k55 : ℕ := 0x1410046000000003000018000000000100000920010813d3d3d
private def k56 : ℕ := 0x1410046000000003000018000000000200002220020813d3d3d
private def k57 : ℕ := 0x1410046000000003000018000000001000040420100817d3d3d
private def k58 : ℕ := 0x1410046000000003000018000000002000002020200813d3d3d
private def k59 : ℕ := 0x1c2000600000000300001800000000000040005000440bcbcbd
private def k60 : ℕ := 0x1000040bcbc15
private def k61 : ℕ := 0x300001800000000000080001000840bcbc9d
private def k62 : ℕ := 0x141000600000000300001800000000000400041004040bcbcbd
private def k63 : ℕ := 0x141000600000000300001800000020000800201008042bebebd
private def k64 : ℕ := 0x1c20046000000003000018000000010000000120010823e3e3d
private def k65 : ℕ := 0x3000018000000020000000020020823e3e1d
private def k66 : ℕ := 0x141004600000000300001800000010000400042010082be3e3d
private def k67 : ℕ := 0x1410046000000003000018000000200000002020200823e3e3d
private def k68 : ℕ := 0x60000300000000000000000000005000440007c7c79
private def k69 : ℕ := 0x60000300000000184000c00000009000840087c7c79
private def k70 : ℕ := 0x60000300000000182000c00000041004040407c7c79
private def k71 : ℕ := 0x60000300000000182000c02000081008042017d7d79
private def k72 : ℕ := 0x60000300000000182000c0000040100044044bcbcb9
private def k73 : ℕ := 0x60000300000000182000c0000080100084108bcbcb9
private def k74 : ℕ := 0x60000300000000182000c0000400100404040bcbcb9
private def k75 : ℕ := 0x60000300000000182000e0000800100804202bebeb9
private def k76 : ℕ := 0x2000080013d3c29
private def k77 : ℕ := 0x60000300000000000000000100002001080013d3d39
private def k78 : ℕ := 0x60000300000000184000c00200002002080213d3d39
private def k79 : ℕ := 0x60000300000000182000c01000042010080417d3d39
private def k80 : ℕ := 0x60000300000000182000c02000002020082013d3d39
private def k81 : ℕ := 0x60000300000000182000c10000002001080923e3e39
private def k82 : ℕ := 0x2000080023e3c29
private def k83 : ℕ := 0x60000300000000182000c20000002002082223e3e39
private def k84 : ℕ := 0x60000300000000182000d0000400201008042be3e39
private def k85 : ℕ := 0x60000300000000182000e00000002020082023e3e39
private def k86 : ℕ := 0x1000041fdfc15
private def k87 : ℕ := 0x200008003bfbc29
private def k88 : ℕ := 0x1c1000a060000305000018180000d0100404040404043fffffd
private def k89 : ℕ := 0x1c10086060000305000018180000e0200808202020203fffffd
private def k90 : ℕ := 0x1000040fcfc15
private def k91 : ℕ := 0x6000030000000000000010000400000400003fffe91
private def k92 : ℕ := 0x6000030000000000000020000800002000003fffe91
private def k93 : ℕ := 0x2000083bfbc15
private def k94 : ℕ := 0x180000c0100004000000043fffd45
private def k95 : ℕ := 0x180000c0200008000000203fffd45
private def k96 : ℕ := 0xc000060a000030300001828200150100404040404043fffff9
private def k97 : ℕ := 0xc000060a0000303000018282008e0200808202020203fffff9
private def k98 : ℕ := 0x300001800000000100004000004003fffd49
private def k99 : ℕ := 0x300001800000000200008000020003fffd49
private def k100 : ℕ := 0xc00006060000303000018180000d0100404040404043fffffd
private def k101 : ℕ := 0xc00006060000303000018180000e0200808202020203fffffd
private def k102 : ℕ := 0x100004001fdfc29
private def k103 : ℕ := 0xc0000600000000000000000000010000400040000003fffea1
private def k104 : ℕ := 0xc0000600000000000000000000020000800200000003fffea1
private def k105 : ℕ := 0x2000080033f3c29
private def tr0 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))))) (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))))) (.n (.n (.n (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2)))) (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))))) (.n (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2)))) (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2)))))) (.n (.n (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2)))) (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))))) (.n (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2)))) (.n (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2))) (.n (.n (.l k2) (.l k2)) (.n (.l k2) (.l k2)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))))) (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))))) (.n (.n (.n (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3)))) (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))))) (.n (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3)))) (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3)))))) (.n (.n (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3)))) (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))))) (.n (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3)))) (.n (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3))) (.n (.n (.l k3) (.l k3)) (.n (.l k3) (.l k3)))))))))
private def tr1 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1c1000a00000000704002800000001c1000a0e0800507040028180000c4100404040404043fffffd)) (.n (.l k1) (.l 0x1c1008600000000704021800000001c100860e0804307040218180000e0202008202020203fffffd)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x1c1000a0a0000307000018180000c1100044040404043fffffd)) (.n (.l k28) (.l 0x1c100860a0000307000018180000c1200048202020203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1c1000a000000005000018180000c0100004040004043fffd6d)) (.n (.l k1) (.l 0x1c10086000000005000018180000c0200008200020203fffd6d)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x1c1000a000000005000018180000c2100084040004043ffffed)) (.n (.l k29) (.l 0x1c10086000000005000018180000c2200088200020203ffffed)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000600000000300001800000001c1000a0a0800305040018180000c4100404040404043fffffd)) (.n (.l k1) (.l 0x141004600000000300001800000001c100860a0802305040118180000e0202008202020203fffffd)))) (.n (.n (.n (.l k42) (.l 0x6000030000000000000010010400400040003ffffd1)) (.n (.l k42) (.l 0x342000a060000309000018280000d002040080808080bfffffd))) (.n (.n (.l k42) (.l k88)) (.n (.l 0x820002048600060c820002047a180e148c3012047a1c121c8a2a1e0482241a050040404040404043ffff82) (.l 0x1c10086060000305000018180000d0200408200820203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1c1000a000000005000018180000c0100004040004043fffd6d)) (.n (.l k1) (.l 0x1c10086000000005000018180000c0200008200020203fffd6d)))) (.n (.n (.n (.l k43) (.l 0x6000030000000000000020010800400100003ffffd1)) (.n (.l k43) (.l 0x3420086060000309000018280000e0020800820202023fffffd))) (.n (.n (.l k43) (.l 0x1c10006060000305000018180000e0100804041004043fffffd)) (.n (.l 0x60000300000000182000c14200060a0000307040018282000e0200820202020203ffff91) (.l k89))))))) (.n (.n (.n (.n (.n (.n (.l k50) (.l k51)) (.n (.l k90) (.l k52))) (.n (.n (.l k30) (.l k53)) (.n (.l k30) (.l k54)))) (.n (.n (.n (.l k50) (.l k51)) (.n (.l 0x180000c1c2000600000000500001800000000000040445000440fcfcfd) (.l k52))) (.n (.n (.l 0x600003000000000000000000000000000000000000000000001040040001000043ffff95) (.l k53)) (.n (.l 0x1000040001000043fffe95) (.l k54))))) (.n (.n (.n (.n (.l k50) (.l k51)) (.n (.l k90) (.l k52))) (.n (.n (.l k30) (.l k53)) (.n (.l k30) (.l k54)))) (.n (.n (.n (.l k50) (.l k51)) (.n (.l 0x180000c1c2000600000000500001800000000000080909000840fcfcfd) (.l k52))) (.n (.n (.l 0x600003000000000000000000000000000000000000000000002100080001000043ffff95) (.l k53)) (.n (.l 0x2000080001000043fffe95) (.l k54)))))) (.n (.n (.n (.n (.n (.l k50) (.l k51)) (.n (.l k86) (.l k52))) (.n (.n (.l k30) (.l k53)) (.n (.l k30) (.l k54)))) (.n (.n (.n (.l k50) (.l k51)) (.n (.l 0x180000c242000600000000500001800000000000404041004040fcfcfd) (.l k52))) (.n (.n (.l 0x10000400001000043fffe95) (.l k53)) (.n (.l 0x820002048600060c820002047a180e148c301e04820002047a1c121c820002050040404041004043ffff96) (.l k54))))) (.n (.n (.n (.n (.l k50) (.l k51)) (.n (.l k86) (.l k52))) (.n (.n (.l k30) (.l k53)) (.n (.l k30) (.l k54)))) (.n (.n (.n (.l k50) (.l k51)) (.n (.l 0) (.l k52))) (.n (.n (.l 0x20000800001000043fffe95) (.l k53)) (.n (.l 0x60000300000000182000c0c2000600000000504001800000020200820201020043ffff95) (.l k54)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x3c1080a1218003070c0018180000c1100044004040407fffffd)) (.n (.l k28) (.l 0x3c108861218023070c0118180000c1200048010101013fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x180000c210008400000000bffffc5)) (.n (.l k29) (.l 0x180000c2200088000000023ffffc5)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x14100060000000030000180000000241000a0e0800307040018280000c4100404040404043fffffd)) (.n (.l k1) (.l 0x1410046000000003000018000000024200c6161004309080218382008e0202008202020203fffffd)))) (.n (.n (.n (.l k91) (.l 0)) (.n (.l 0x820002049010060482000204880a0a148c1e0e048600060c8e1412047c140e050040404040404043fffe92) (.l 0x43000a0600003010c00281860015002040084840484bffffd1))) (.n (.n (.l k91) (.l k88)) (.n (.l 0x820002048600060c820002047a180e14883012048600060c82241a047a180e150040404040404043ffff92) (.l 0x1c10086060000305000018180000d0200408200408103fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k92) (.l 0)) (.n (.l 0x182000c0000000060000300000000182000e0000820002000203fffe91) (.l 0x4300060600003010c0018186000e0020800a22022223ffffd1))) (.n (.n (.l k92) (.l 0x1c10046060000305000018180000e0100804042010083fffffd)) (.n (.l 0x60000300000000182000c0c20006060000305040018182000e0200820202020203ffff91) (.l k89))))))) (.n (.n (.n (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l k93) (.l k57)) (.n (.l k93) (.l k58)))) (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l 0x600003000000000000000242000600000000500001800000001080040082008083bfbfbd) (.l k57)) (.n (.l 0x1000040002000083bfbe95) (.l k58))))) (.n (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l k93) (.l k57)) (.n (.l k93) (.l k58)))) (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l 0x600003000000000000000242004600000000500001800000002200080202020083bfbfbd) (.l k57)) (.n (.l 0x2000080002000083bfbe95) (.l k58)))))) (.n (.n (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l k32) (.l k57)) (.n (.l k32) (.l k58)))) (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l 0x10000400002000083fffe95) (.l k57)) (.n (.l 0x60000300000000182000c042880600000000500001800000010040404042004083ffff9d) (.l k58))))) (.n (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l k32) (.l k57)) (.n (.l k32) (.l k58)))) (.n (.n (.n (.l k38) (.l k55)) (.n (.l k38) (.l k56))) (.n (.n (.l 0x20000800002000083bfbe95) (.l k57)) (.n (.l 0x600003000000000000000242004600000000500001800000020200800202020083bfbfbd) (.l k58)))))))))
private def tr2 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4)))) (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))))) (.n (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4)))) (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4)))))) (.n (.n (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4)))) (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))))) (.n (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4)))) (.n (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))) (.n (.n (.l k4) (.l k4)) (.n (.l k4) (.l k4))))))) (.n (.n (.n (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5)))) (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))))) (.n (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5)))) (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5)))))) (.n (.n (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5)))) (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))))) (.n (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5)))) (.n (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5))) (.n (.n (.l k5) (.l k5)) (.n (.l k5) (.l k5)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6)))) (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))))) (.n (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6)))) (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6)))))) (.n (.n (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6)))) (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))))) (.n (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6)))) (.n (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))) (.n (.n (.l k6) (.l k6)) (.n (.l k6) (.l k6))))))) (.n (.n (.n (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7)))) (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))))) (.n (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7)))) (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7)))))) (.n (.n (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7)))) (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))))) (.n (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7)))) (.n (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7))) (.n (.n (.l k7) (.l k7)) (.n (.l k7) (.l k7)))))))))
private def tr3 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k34) (.l 0x10000410000403fffd69)) (.n (.l 0x600003000000000000000000000000000000000000000000000004000010000403fffd29) (.l 0x20000810000403fffd69))) (.n (.n (.l k34) (.l 0x1400006000000007040018000000000000000e0800300000000180000c4100404010400443fffffd)) (.n (.l k34) (.l 0x1400006000000007040218000000000000000e0804300000000180000e0202008012000603fffffd)))) (.n (.n (.n (.l 0x1000040010000403fffea9) (.l 0x1010040410000403ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000001004040010000403ffffa9) (.l 0x1020040810000403ffffe9))) (.n (.n (.l 0x1000040010000403fffea9) (.l 0xa0000300000000180000c1100044010400443fffffd)) (.n (.l 0x60000300000000182000c000000000000000000000000000001004040410000403ffffa9) (.l 0xa0000300000000180000c1200048012000603fffffd))))) (.n (.n (.n (.n (.l 0xc000060000000000000000000000000000000000000000000000000000400000010000403fffe29) (.l 0xc000060000000000000000000000000000000000000000000000000000410000410000403ffff69)) (.n (.l 0xc000060600003000000000000000000000000000000000000000000000404000010000403ffff29) (.l 0xc000060000000000000000000000000000000000000000000000000000420000810000403ffff69))) (.n (.n (.l 0xc000060000000000000000000000000000000000000000000000000000400000010000403fffe29) (.l 0xc00006000000000000000000000000000000e0000300000000180000c0500004010400443ffff6d)) (.n (.l 0xc000060a00003000000001820014000000000000000000000000000000404000410000403fffe29) (.l 0xc0000600000000b08021800000000000000161004300000000180000c0600048012000603fffffd)))) (.n (.n (.n (.l 0x2000080010000403fffea9) (.l 0x2010080410000403ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000002004080010000403ffffa9) (.l 0x2020080810000403ffffe9))) (.n (.n (.l 0x2000080010000403fffea9) (.l 0x180000c2100084010000443ffffed)) (.n (.l 0x60000300000000182000c000000000000000000000000000002010080410000403ffffa9) (.l 0x180000c2200088010000603ffffed)))))) (.n (.n (.n (.n (.n (.l k34) (.l 0x10000410000403fffd69)) (.n (.l 0x600003000000000000000000000000000000000000000000000004000010000403fffd29) (.l 0x20000810000403fffd69))) (.n (.n (.l k34) (.l 0x1410006000000003000018000000000000000a0800300000000180000c4100404010400443fffffd)) (.n (.l k34) (.l 0x1410046000000003000018000000000000000a0802300000000180000e0202008012000603fffffd)))) (.n (.n (.n (.l 0x10000400010000403fffea9) (.l 0x6000030000000000000010010400410040403fffff9)) (.n (.l 0x600003000000000000000000000000000000000000000000010004400010000403ffffa9) (.l 0x60000300000000280000d002040081008040bfffffd))) (.n (.n (.l 0x10000400010000403fffea9) (.l 0x60000300000000180000d0100404010400443fffffd)) (.n (.l 0x60000300000000182000c00000000a0800300000000185000d0040404010400443ffffa9) (.l 0x60000300000000180000d0200408010800603fffffd))))) (.n (.n (.n (.n (.l k34) (.l 0x14100060000000030000180000000000000000000000000000000000000410040410000403ffffe9)) (.n (.l 0xc1000a0600003050000180000000000000000000000000000000000000404040010000403fffd29) (.l 0x14100460000000030000180000000000000000000000000000000000000420100810000403ffffe9))) (.n (.n (.l k34) (.l 0x180000c0100004010000443fffd6d)) (.n (.l k34) (.l 0x180000c0200008010000603fffd6d)))) (.n (.n (.n (.l 0x20000800010000403fffea9) (.l 0x6000030000000000000020010800410100403fffff9)) (.n (.l 0x60000300000000380000c00000000a000030000000000000020004800410040403ffffb9) (.l 0x60000300000000280000e0020800810200423fffffd))) (.n (.n (.l 0x20000800010000403fffea9) (.l 0x60000300000000180000e0100804011000443fffffd)) (.n (.l 0x60000300000000182000c00000000a0000300000000282000e0200820012000603ffffb9) (.l 0x60000300000000180000e0200808012000603fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8)))) (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))))) (.n (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8)))) (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8)))))) (.n (.n (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8)))) (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))))) (.n (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8)))) (.n (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8))) (.n (.n (.l k8) (.l k8)) (.n (.l k8) (.l k8)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k34) (.l 0x140000600000000a06001800000000000000120c00300000000180000c0410040410040407fffffd)) (.n (.l 0x92080e1c8600060c9218160486100e0482000204960c1204820002048e080a140404040410040407fffd2a) (.l 0x140000600000000a06021800000000000000120c04300000000180000c1020100810040413fffffd))) (.n (.n (.l k34) (.l 0x100004010000403fffd69)) (.n (.l k34) (.l 0x200008010000403fffd69)))) (.n (.n (.n (.l 0x6000030000000000000001000040010040403fffeb9) (.l 0x60000300000000180000c1010040410040407fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1004040410040407ffffb9) (.l 0x60000300000000180000c1020040810040413fffffd))) (.n (.n (.l 0x6000030000000000000001000040010040403fffeb9) (.l 0x60000300000000180000c1100044010040407fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1004040410040407ffffb9) (.l 0x60000300000000180000c1200048010040413fffffd))))) (.n (.n (.n (.n (.l 0xc000060000000030400280000000000000006080050000000000000000400040010040403fffe29) (.l 0xc00006000000007040018000000000000000e0800300000000180000c0410040410040407fffffd)) (.n (.l 0xc000060600003030400281820014000000006080050000000018200140404040410040407ffff29) (.l 0xc00006000000007040218000000000000000e0804300000000180000c0420040810040413fffffd))) (.n (.n (.l 0xc000060000000030400280000000000000006080050000000000000000400040010040403fffe29) (.l 0xc000060000000010800280000000000000002100050000000018400140500044010040407ffff69)) (.n (.l 0xc00006040c0050306002818300140000000040c0050000000018300140404040410040407fffe29) (.l 0xc0000600000000904001800000000000000120800300000000280000c0600048010040407fffffd)))) (.n (.n (.n (.l 0x6000030000000000000002000080010100403fffeb9) (.l 0x60000300000000180000c2010080410100407fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c2004080410100407ffffb9) (.l 0x60000300000000180000c2020080810100413fffffd))) (.n (.n (.l 0x820002048a000a14820002047a803a34820002048600060c820002047e401e1c2010080410100407ffffba) (.l 0x60000300000000180000c210008401010040bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c2010080410100407ffffb9) (.l 0x60000300000000180000c2200088010100423fffffd)))))) (.n (.n (.n (.n (.n (.l k34) (.l 0x2420006000000005000018000000000000000e1000300000000180000c0410040410040407fffffd)) (.n (.l 0x8c1e0e048600060c8e1412047c140e04820002049010060482000204880a0a140404040410040407fffd2a) (.l 0x180000c0020000810000413fffd6d))) (.n (.n (.l k34) (.l 0x1410006000000003000018000000000000000e0800300000000280000c4100404010400443fffffd)) (.n (.l k34) (.l 0x141004600000000300001800000000000000161004300000000382008e0202008012000603fffffd)))) (.n (.n (.n (.l 0x6000030000000000000010000400010400403fffeb9) (.l 0x60000300000000180000d0010400410400407fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0004404410400447ffffb9) (.l 0x60000300000000180000d0020400810400413fffffd))) (.n (.n (.l 0x6000030000000000000010000400010400403fffeb9) (.l 0x60000300000000180000d0100404010400443fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0040404010400443ffffb9) (.l 0x60000300000000180000d0200408010400503fffffd))))) (.n (.n (.n (.n (.l k34) (.l 0x1410006000000003000018000000000000000a0800300000000180000c0410040410040407fffffd)) (.n (.l 0xc1800a06000030206002818300140000000060c0050000000010300140404040410040407fffd29) (.l 0x1410046000000003000018000000000000000a0802300000000180000c0420100810040413fffffd))) (.n (.n (.l k34) (.l 0x100004010000403fffd69)) (.n (.l k34) (.l 0x200008010000403fffd69)))) (.n (.n (.n (.l 0x6000030000000000000020000800012000403fffeb9) (.l 0x60000300000000180000e0010800412000407fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0004820412000607ffffb9) (.l 0x60000300000000180000e0020800812000413fffffd))) (.n (.n (.l 0x6000030000000000000020000800012000403fffeb9) (.l 0x60000300000000180000e0100804012000483fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0200820012000603ffffb9) (.l 0x60000300000000180000e0200808012000603fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9)))) (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))))) (.n (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9)))) (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9)))))) (.n (.n (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9)))) (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))))) (.n (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9)))) (.n (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9))) (.n (.n (.l k9) (.l k9)) (.n (.l k9) (.l k9)))))))))
private def tr4 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))))) (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))))) (.n (.n (.n (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10)))) (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))))) (.n (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10)))) (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10)))))) (.n (.n (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10)))) (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))))) (.n (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10)))) (.n (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10))) (.n (.n (.l k10) (.l k10)) (.n (.l k10) (.l k10)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))))) (.n (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))) (.n (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0)))) (.n (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))) (.n (.n (.l k0) (.l k0)) (.n (.l k0) (.l k0))))))) (.n (.n (.n (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11)))) (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))))) (.n (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11)))) (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11)))))) (.n (.n (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11)))) (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))))) (.n (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11)))) (.n (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11))) (.n (.n (.l k11) (.l k11)) (.n (.l k11) (.l k11)))))))))
private def tr5 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0xb6282e448200020494161e2482000204c0424a5496262634a62c3a348600060c4100404040404043fffffe)) (.n (.l k1) (.l 0x7040218000000000000000e0804300000000180000c0202008002000203fffdd5)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x82000204820002048200020482000204ba1032448a000a148e000e1c8600060c1100044004400443fffffe)) (.n (.l k28) (.l 0x34400860a0000307000018180000c1200048012001203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k94)) (.n (.l k1) (.l k95)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x5000018180000c2100084000000843ffffcd)) (.n (.l k29) (.l 0x5000018180000c2200088000002203ffffcd)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000600000000300001800000002c2000a0a0800307040018180000c4100404040404043fffffd)) (.n (.l k1) (.l 0x141004600000000300001800000005c7110a0a080230b080218180000e0202008202020203fffffd)))) (.n (.n (.n (.l k42) (.l 0x6000030000000000000010010400400040003ffffd1)) (.n (.l k42) (.l 0x60000300000000280000d002040080008000bffffd5))) (.n (.n (.l k42) (.l k88)) (.n (.l 0x60000300000000182000c043000a0a08003010a0028185000d0040404040404043ffff81) (.l 0x1c10086060000305000018180000d0200408040810203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k94)) (.n (.l k1) (.l k95)))) (.n (.n (.n (.l k43) (.l 0x6000030000000000000020010800400100003ffffd1)) (.n (.l k43) (.l 0x60000300000000280000e0020800800200023ffffd5))) (.n (.n (.l k43) (.l 0x1c10006060000305000018180000e0100804201008043fffffd)) (.n (.l 0x60000300000000182000c14100060a0000305040018282000e0200820202020203ffff91) (.l k89))))))) (.n (.n (.n (.n (.n (.n (.l k90) (.l 0x300001800000002c3000600000000500001800000000000040405000440fcfcfd)) (.n (.l k90) (.l 0x30000180000000000000000000000500001800000000000080801000840fcfcdd))) (.n (.n (.l k30) (.l 0x30000180000000242000600000000500001800000000000404041004040fcfcfd)) (.n (.l k30) (.l 0)))) (.n (.n (.n (.l k59) (.l k59)) (.n (.l k59) (.l k59))) (.n (.n (.l k59) (.l k59)) (.n (.l k59) (.l k59))))) (.n (.n (.n (.n (.l k60) (.l k60)) (.n (.l k60) (.l k60))) (.n (.n (.l k60) (.l k60)) (.n (.l k60) (.l k60)))) (.n (.n (.n (.l k61) (.l k61)) (.n (.l k61) (.l k61))) (.n (.n (.l k61) (.l k61)) (.n (.l k61) (.l k61)))))) (.n (.n (.n (.n (.n (.l k86) (.l 0x30000180000000242000600000000500001800000000010400441004041fdfdfd)) (.n (.l k86) (.l 0x30000180000000242004600000000500001800000000021000901010041fdfdfd))) (.n (.n (.l k30) (.l 0x30000180000000242000600000000500001800000000100404041004041fdfdfd)) (.n (.l k30) (.l 0x14100460000000030000180000000345108a00000000500001800000020202008201020043fffffd)))) (.n (.n (.n (.l k62) (.l k62)) (.n (.l k62) (.l k62))) (.n (.n (.l k62) (.l k62)) (.n (.l k62) (.l k62))))) (.n (.n (.n (.n (.l k86) (.l 0x10000401000041fdfd55)) (.n (.l k86) (.l 0x20000801000041fdfd55))) (.n (.n (.l k30) (.l 0x100004001000041fdfd55)) (.n (.l k30) (.l 0x200008001000043fffd55)))) (.n (.n (.n (.l k63) (.l k63)) (.n (.l k63) (.l k63))) (.n (.n (.l k63) (.l k63)) (.n (.l k63) (.l k63)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x180000c1100044000000007ffffc5)) (.n (.l k28) (.l 0x180000c1200048000000013ffffc5))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x180000c210008400000000bffffc5)) (.n (.l k29) (.l 0x180000c2200088000000023ffffc5)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x14100060000000030000180000000342000a0e0800309040018280000c4100404040404043fffffd)) (.n (.l k1) (.l 0)))) (.n (.n (.n (.l 0xc1000a06000030500001800000010000400040404003fffe91) (.l 0x42000a060000301080018184000d0010400440404043ffffd1)) (.n (.l 0x60c0050000000010300140c1800a06000030206002818300150040404040404043fffe91) (.l 0x42000a06000030108002818400150020400840404043ffffd1))) (.n (.n (.l 0xc1000a06000030500001800000010000400040404003fffe91) (.l k88)) (.n (.l 0x60000300000000182000c0c1000a060000303040018182000d0040404040404043ffff91) (.l 0x1c10086060000305000018180000d0200408040404103fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l 0xc1000606000030500001800000020000800202020003fffe91) (.l 0x420006060000301080018184000e0010800602020203ffffd1)) (.n (.l 0x60c00300000000103000c0c18006060000302060018183000e0200820202020203fffe91) (.l 0x420006060000301080018184000e0020800a02020203ffffd1))) (.n (.n (.l 0xc1000606000030500001800000020000800202020003fffe91) (.l 0x1c10046060000305000018180000e0100804202020083fffffd)) (.n (.l 0x60000300000000182000c0c10006060000303040018182000e0200820202020203ffff91) (.l k89))))))) (.n (.n (.n (.n (.n (.n (.l k39) (.l k39)) (.n (.l k39) (.l k39))) (.n (.n (.l k39) (.l k39)) (.n (.l k39) (.l k39)))) (.n (.n (.n (.l k64) (.l k64)) (.n (.l k64) (.l k64))) (.n (.n (.l k64) (.l k64)) (.n (.l k64) (.l k64))))) (.n (.n (.n (.n (.l k39) (.l k39)) (.n (.l k39) (.l k39))) (.n (.n (.l k39) (.l k39)) (.n (.l k39) (.l k39)))) (.n (.n (.n (.l k65) (.l k65)) (.n (.l k65) (.l k65))) (.n (.n (.l k65) (.l k65)) (.n (.l k65) (.l k65)))))) (.n (.n (.n (.n (.n (.l k32) (.l 0x141000600000000300001800000003c5884600000000704001800000009010800492009083fffffd)) (.n (.l k32) (.l 0))) (.n (.n (.l k32) (.l 0x141000600000000300001800000002c2000a00000000704001800000004100404042004083fffffd)) (.n (.l k32) (.l 0x1410046000000003000018000000044610ca00000000704011800000020202008202020083fffffd)))) (.n (.n (.n (.l k66) (.l k66)) (.n (.l k66) (.l k66))) (.n (.n (.l k66) (.l k66)) (.n (.l k66) (.l k66))))) (.n (.n (.n (.n (.l k32) (.l 0x10000402000083fffd55)) (.n (.l k32) (.l 0x20000802000083fffd55))) (.n (.n (.l k32) (.l 0x100004002000083fffd55)) (.n (.l k32) (.l 0x200008002000083fffd55)))) (.n (.n (.n (.l k67) (.l k67)) (.n (.l k67) (.l k67))) (.n (.n (.l k67) (.l k67)) (.n (.l k67) (.l k67)))))))))
private def tr6 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12)))) (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))))) (.n (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12)))) (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12)))))) (.n (.n (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12)))) (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))))) (.n (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12)))) (.n (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))) (.n (.n (.l k12) (.l k12)) (.n (.l k12) (.l k12))))))) (.n (.n (.n (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13)))) (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))))) (.n (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13)))) (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13)))))) (.n (.n (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13)))) (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))))) (.n (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13)))) (.n (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13))) (.n (.n (.l k13) (.l k13)) (.n (.l k13) (.l k13)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14)))) (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))))) (.n (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14)))) (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14)))))) (.n (.n (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14)))) (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))))) (.n (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14)))) (.n (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))) (.n (.n (.l k14) (.l k14)) (.n (.l k14) (.l k14))))))) (.n (.n (.n (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15)))) (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))))) (.n (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15)))) (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15)))))) (.n (.n (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15)))) (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))))) (.n (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15)))) (.n (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15))) (.n (.n (.l k15) (.l k15)) (.n (.l k15) (.l k15)))))))))
private def tr7 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k35) (.l 0x10000420000803fffd69)) (.n (.l 0x600003000000000000000000000000000000000000000000000020000020000803fffd29) (.l 0x20000820000803fffd69))) (.n (.n (.l k35) (.l 0x242000a000000005080028000000000000000e1000500000000180000c4100404020400843fffffd)) (.n (.l k35) (.l 0x2420086000000005080218000000000000000e1004300000000180000e0202008022000a03fffffd)))) (.n (.n (.n (.l 0x1000040020000803fffea9) (.l 0x1010040420000803ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000001020040020000803ffffa9) (.l 0x1020040820000803ffffe9))) (.n (.n (.l 0x1000040020000803fffea9) (.l 0xa0000300000000180000c1100044020400843fffffd)) (.n (.l 0x60000300000000182000c000000000000000000000000000001008042020000803ffffa9) (.l 0xa0000300000000180000c1200048022000a03fffffd))))) (.n (.n (.n (.n (.l 0xc000060000000000000000000000000000000000000000000000000002000000020000803fffe29) (.l 0xc000060000000000000000000000000000000000000000000000000002010000420000803ffff69)) (.n (.l 0xc000060600003000000000000000000000000000000000000000000002020000020000803ffff29) (.l 0xc000060000000000000000000000000000000000000000000000000002020000820000803ffff69))) (.n (.n (.l 0xc000060000000000000000000000000000000000000000000000000002000000020000803fffe29) (.l 0xc0000600000000000000000000000000000000000000000000180000c2100004020000843ffff6d)) (.n (.l 0xc000060a0000300000000182000c000000000000000000000000000002020002020000803fffe29) (.l 0xc0000600000000700001800000000000000000000000000000180000c2200208020000a03ffffed)))) (.n (.n (.n (.l 0x2000080020000803fffea9) (.l 0x2010080420000803ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000002020080020000803ffffa9) (.l 0x2020080820000803ffffe9))) (.n (.n (.l 0x2000080020000803fffea9) (.l 0x180000c2100084020000843ffffed)) (.n (.l 0x60000300000000182000c000000000000000000000000000002020082020000803ffffa9) (.l 0x180000c2200088020000a03ffffed)))))) (.n (.n (.n (.n (.n (.l k35) (.l 0x10000420000803fffd69)) (.n (.l 0x600003000000000000000000000000000000000000000000000020000020000803fffd29) (.l 0x20000820000803fffd69))) (.n (.n (.l k35) (.l 0x1410006000000003000018000000000000000a0800300000000180000c4100404020400843fffffd)) (.n (.l k35) (.l 0x1410046000000003000018000000000000000a0802300000000180000e0202008022000a03fffffd)))) (.n (.n (.n (.l 0x10000400020000803fffea9) (.l 0x6000030000000000000010010400420040803fffff9)) (.n (.l 0x600003000000000000000000000000000000000000000000010020400020000803ffffa9) (.l 0x60000300000000280000d002040082008080bfffffd))) (.n (.n (.l 0x10000400020000803fffea9) (.l 0x60000300000000180000d0100404020400843fffffd)) (.n (.l 0x60000300000000182000c00000000a0800300000000185000d0040404020400843ffffa9) (.l 0x60000300000000180000d0200408020800a03fffffd))))) (.n (.n (.n (.n (.l k35) (.l 0x14100060000000030000180000000000000000000000000000000000002010080420000803ffffe9)) (.n (.l 0xc100060600003050000180000000000000000000000000000000000002020200020000803fffd29) (.l 0x14100460000000030000180000000000000000000000000000000000002020200820000803ffffe9))) (.n (.n (.l k35) (.l 0x180000c0100004020000843fffd6d)) (.n (.l k35) (.l 0x180000c0200008020000a03fffd6d)))) (.n (.n (.n (.l 0x20000800020000803fffea9) (.l 0x6000030000000000000020010800420100803fffff9)) (.n (.l 0x60000300000000184000c00000000a0000300000000284000e0020802020200823ffffb9) (.l 0x60000300000000280000e0020800820200823fffffd))) (.n (.n (.l 0x20000800020000803fffea9) (.l 0x60000300000000180000e0100804021000843fffffd)) (.n (.l 0x60000300000000182000c00000000a0000300000000282000e0200820022000a03ffffb9) (.l 0x60000300000000180000e0200808022000a03fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16)))) (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))))) (.n (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16)))) (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16)))))) (.n (.n (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16)))) (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))))) (.n (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16)))) (.n (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16))) (.n (.n (.l k16) (.l k16)) (.n (.l k16) (.l k16)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k35) (.l 0x180000c001000042000080bfffd6d)) (.n (.l 0x60000300000000182000c0000000000000000000000182000c0020002020000823fffd29) (.l 0x180000c0020000820000823fffd6d))) (.n (.n (.l k35) (.l 0x100004020000803fffd69)) (.n (.l k35) (.l 0x200008020000803fffd69)))) (.n (.n (.n (.l 0xa0000300000000283000c0000000060000300000000203000c1008040820080823ffffb9) (.l 0x60000300000000180000c101004042008080bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1020042020080823ffffb9) (.l 0x60000300000000180000c1020040820080823fffffd))) (.n (.n (.l 0x6000030000000000000001000040020080803fffeb9) (.l 0x60000300000000180000c1100044020080807fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1008042020080823ffffb9) (.l 0x60000300000000180000c1200048020080813fffffd))))) (.n (.n (.n (.n (.l 0x8600060c92080e1c86100e0492181604820002048e080a1482000204960c12042020202020200823fffe2a) (.l 0xc00006000000007040118000000000000000e0802300000000180000c201020042020080bfffffd)) (.n (.l 0xc00006060000303040018182000c0000000060800300000000182000c2020202020200823ffff29) (.l 0xc00006000000007040218000000000000000e0804300000000180000c2020200820200823fffffd))) (.n (.n (.l 0x8600060c9e1012248e0e0e049a221e048200020490080a14820002048c1a16042020202020200823fffe2a) (.l 0xc0000600000000108001800000000000000021000300000000184000c2100204020200823ffff69)) (.n (.l 0xc00006040c00303060018183000c0000000040c00300000000183000c2020202020200823fffe29) (.l 0xc0000600000000904021800000000000000120804300000000280000c2200208020200823fffffd)))) (.n (.n (.n (.l 0xa0000300000000283000c0000000060000300000000203000c2020082020200823ffffb9) (.l 0x60000300000000180000c201008042020080bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c2020082020200823ffffb9) (.l 0x60000300000000180000c2020080820200823fffffd))) (.n (.n (.l 0xa0000300000000284000c0000000060000300000000184000c2020082020200823ffffb9) (.l 0x60000300000000180000c210008402020080bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c2020082020200823ffffb9) (.l 0x60000300000000180000c2200088020200823fffffd)))))) (.n (.n (.n (.n (.n (.l k35) (.l 0x7b007a74820002048a000a1482000204820002047e803e3c820002048600060c201008042020080bfffffe)) (.n (.l 0x60000300000000182000c0000000000000000000000182000c0020002020000823fffd29) (.l 0x180000c0020000820000823fffd6d))) (.n (.n (.l k35) (.l 0x1410006000000003000018000000000000000e0800300000000280000c4100404020400843fffffd)) (.n (.l k35) (.l 0x141004600000000300001800000000000000161004300000000382008e0202008022000a03fffffd)))) (.n (.n (.n (.l 0xa000030000000000000000000000060000300000000380000d0040400020400843ffffb9) (.l 0x60000300000000180000d001040042040080bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0020406020400863ffffb9) (.l 0x60000300000000180000d0020400820400823fffffd))) (.n (.n (.l 0x6000030000000000000010000400020400803fffeb9) (.l 0x60000300000000180000d0100404020400843fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0040404020400843ffffb9) (.l 0x60000300000000180000d0200408020400903fffffd))))) (.n (.n (.n (.n (.l k35) (.l 0x1410006000000003000018000000000000000a0800300000000180000c201008042020080bfffffd)) (.n (.l 0xc18006060000302060018183000c0000000060c00300000000103000c2020202020200823fffd29) (.l 0x1410046000000003000018000000000000000a0802300000000180000c2020200820200823fffffd))) (.n (.n (.l k35) (.l 0x100004020000803fffd69)) (.n (.l k35) (.l 0x200008020000803fffd69)))) (.n (.n (.n (.l 0xa0000300000000284000c0000000060000300000000184000e0200820022000a03ffffb9) (.l 0x60000300000000180000e001080042200080bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0020822022000a23ffffb9) (.l 0x60000300000000180000e0020800822000823fffffd))) (.n (.n (.l 0x6000030000000000000020000800022000803fffeb9) (.l 0x60000300000000180000e0100804022000883fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0200820022000a03ffffb9) (.l 0x60000300000000180000e0200808022000a03fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17)))) (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))))) (.n (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17)))) (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17)))))) (.n (.n (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17)))) (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))))) (.n (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17)))) (.n (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17))) (.n (.n (.l k17) (.l k17)) (.n (.l k17) (.l k17)))))))))
private def tr8 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000a0000000050400280000000141000a0a080050300001828200144100404040404043ffff59)) (.n (.l k1) (.l 0x1410046000000005040118000000014100460a0802303000018282008e0202008202020203ffff59)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x181800a0a0c0050300001820300141100044040404043ffffd9)) (.n (.l k28) (.l 0x18180460a0c02303000018203008c1200048202020203ffffd9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0xa000030300001828200140100004000404043fffd59)) (.n (.l k1) (.l 0xa0000303000018282008c0200008002020203fffd59)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x1c200060a100030300001818400142100084040404043fffff9)) (.n (.l k29) (.l 0x1c200460a1002303000018184008c2200088202020203fffff9)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1410006000000003000018000000014100060a080030300001828200144100404040404043fffff9)) (.n (.l k1) (.l 0x1410046000000003000018000000014100460a0802303000018282008e0202008202020203fffff9)))) (.n (.n (.n (.l k42) (.l 0xc0000600000000000000000000010010400404000003ffffe1)) (.n (.l k42) (.l 0xc0000600000000000000000000010020400808000003ffffe1))) (.n (.n (.l k42) (.l k96)) (.n (.l 0x820002048600060c820002047a180e147a1c121c8a2a1e0482241a048c3012050040404040404043ffff82) (.l 0xc000060a0000303000018282008d0200408082020203fffff9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0xa000030300001828200140100004000404043fffd59)) (.n (.l k1) (.l 0xa0000303000018282008c0200008002020203fffd59)))) (.n (.n (.n (.l k43) (.l 0xc0000600000000000000000000020010800410000003ffffe1)) (.n (.l k43) (.l 0xc0000600000000000000000000020020800820000003ffffe1))) (.n (.n (.l k43) (.l 0xc000060a0000303000018282000e0100804100404043fffff9)) (.n (.l 0x60000300000000182000c14000060e0800305040018284000e0200820202020203ffffa1) (.l k97))))))) (.n (.n (.n (.n (.n (.n (.l 0x1c1000a0e0800503000018180000c1c1000a00000000704002800000000404040404100407fffffd) (.l 0x14100060000000030000180000000141000600000000300001800000000410040404100407fffffd)) (.n (.l 0x141000a0000000030000180000000141000a00000000000000000000000400040004100007fffcb5) (.l 0x14100460000000030000180000000141004600000000300001800000000420040804101007fffffd))) (.n (.n (.l 0x141000a0a08005030000182820014141000a00000000504002800000000404040404100407fffdb5) (.l 0x14100060000000030000180000000141000600000000300001800000004500044044104007fffffd)) (.n (.l 0x141000a0000000030000180000000141000a00000000000000000000000400040004100007fffcb5) (.l 0x14100460000000030000180000000141004600000000300001800000020600048204120007fffffd)))) (.n (.n (.n (.l 0xe0800300000000180000c0c0000600000000704001800000001004040404100407fffffd) (.l 0xc0000600000000300001800000001010040404100407fffffd)) (.n (.l 0xc0000600000000000000000000001000040004100007fffeb5) (.l 0xc0000600000000300001800000001020040804101007fffffd))) (.n (.n (.l 0x60000300000000182000c0c0000600000000304001800000001004040404100407ffffb5) (.l 0xc0000600000000300001800000001100044004104007fffffd)) (.n (.l 0xc0000600000000000000000000001000040004100007fffeb5) (.l 0xc0000600000000300001800000001200048004120007fffffd))))) (.n (.n (.n (.n (.l 0xac26363ca80e1e2c8e181e2c8600060c9e1c2234820002048a181a24820002040404040404100407fffffe) (.l 0x201800600000000500001800000001c1800600000000300001800000000410040404100407fffffd)) (.n (.l k36) (.l 0x201804600000000500001800000001c1804600000000300001800000001020100804101007fffffd))) (.n (.n (.l k36) (.l 0x242000600000000500001800000001c2000600000000300001800000004100404040104007fffffd)) (.n (.l k36) (.l 0x500001800000001c0000600000000300001800000000202008200120007fffdfd)))) (.n (.n (.n (.l 0xe0800300000000180000c0c0000600000000704001800000002004080410100407fffffd) (.l 0xc0000600000000300001800000002010080410100407fffffd)) (.n (.l 0xc0000600000000000000000000002000080010100007fffeb5) (.l 0xc0000600000000300001800000002020080810101007fffffd))) (.n (.n (.l 0x60000300000000182000c0c0000600000000304001800000002010080410100407ffffb5) (.l 0xc0000600000000300001800000002100084010104007fffffd)) (.n (.l 0x820002048a000a14820002047a803a348600060c820002047e401e1c820002042010080410100407ffffb6) (.l 0xc0000600000000300001800000002200088010120007fffffd)))))) (.n (.n (.n (.n (.n (.l 0x1c1000a0e0800507040028180000c1c1000a00000000704002800000000404040404100407fffffd) (.l 0x14100060000000030000180000000141000600000000300001800000000410040404100407fffffd)) (.n (.l k36) (.l 0x14100460000000030000180000000141004600000000300001800000000420100804101007fffffd))) (.n (.n (.l k36) (.l 0x14100060000000030000180000000141000600000000300001800000004100404040104007fffffd)) (.n (.l k36) (.l 0x14100460000000030000180000000141004600000000300001800000020202008200120007fffffd)))) (.n (.n (.n (.l 0xe0800300000000180000c140000600000000704001800000010004400404100407fffffd) (.l 0xc0000600000000300001800000010010400404100407fffffd)) (.n (.l 0x10000400000100007fffe95) (.l 0xc0000600000000300001800000010020400808101007fffffd))) (.n (.n (.l 0x10000400000100007fffe95) (.l 0xc0000600000000300001800000010100404040104007fffffd)) (.n (.l 0x60000300000000182000c14100060000000030a001800000010040404040104007ffff95) (.l 0xc0000600000000300001800000010200408080120007fffffd))))) (.n (.n (.n (.n (.l 0xc0424a5496262634a62c3a348600060cb6282e448200020494161e24820002040404040404100407fffffe) (.l 0x242000600000000500001800000001c2000600000000300001800000000410040404100407fffffd)) (.n (.l k36) (.l 0x300001800000000020000800101007fffd5d))) (.n (.n (.l k36) (.l 0x300001800000000100004000104007fffd5d)) (.n (.l k36) (.l 0x300001800000000200008000120007fffd5d)))) (.n (.n (.n (.l 0xe1000500000000180000c242000a00000000508002800000020004800404100407fffffd) (.l 0xc0000600000000300001800000020010800410100407fffffd)) (.n (.l 0x20000800000100007fffe95) (.l 0xc0000600000000300001800000020020800820101007fffffd))) (.n (.n (.l 0x20000800000100007fffe95) (.l 0xc0000600000000300001800000020100804100104007fffffd)) (.n (.l 0x60000300000000182000c140000600000000504001800000020200820200120007ffffb5) (.l 0xc0000600000000300001800000020200808200120007fffffd)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000a0000000000000000000000141000a00000000300001800000004100004040004003ffff49)) (.n (.l k1) (.l 0)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x182800a0a140050300001820500141100044044444047ffffd9)) (.n (.l k28) (.l 0x18280460a1402303000018205008c1200048212120213ffffd9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k98)) (.n (.l k1) (.l k99)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0)) (.n (.l k29) (.l 0)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1410006000000003000018000000014100060e080030300001838400144100404040404043fffff9)) (.n (.l k1) (.l 0x14100460000000030000180000000141004616100430300001858a21160202008202020203fffff9)))) (.n (.n (.n (.l k42) (.l 0xc0000600000000000000000000010010400404000003ffffe1)) (.n (.l k42) (.l 0xc000060218003030c00180860015002040080808080bffffe1))) (.n (.n (.l k42) (.l k96)) (.n (.l 0x60000300000000182000c14100060214005030a001808600150040404040404043ffff81) (.l 0xc000060a0000303000018282008d0200408081020043fffff9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k98)) (.n (.l k1) (.l k99)))) (.n (.n (.n (.l k43) (.l 0xc0000600000000000000000000020010800410000003ffffe1)) (.n (.l k43) (.l 0xc000060218003030c0018086000e0020800820202023ffffe1))) (.n (.n (.l k43) (.l 0xc000060a0000303000018282000e0100804100804203fffff9)) (.n (.l 0x60000300000000182000c14000060a0800305040018282000e0200820202020203ffffa1) (.l k97))))))) (.n (.n (.n (.n (.n (.n (.l 0x1c100860e0804303000018180000c1c100860000000070402180000000202020202020200bfffffd) (.l 0x1410046000000003000018000000014100460000000030000180000000201020042020080bfffffd)) (.n (.l 0) (.l 0x1410046000000003000018000000014100460000000030000180000000202020082020200bfffffd))) (.n (.n (.l 0x14100460a0802303000018282008c14100460000000050401180000000202020202020200bfffdb5) (.l 0x1410046000000003000018000000014100460000000030000180000000610020406020400bfffffd)) (.n (.l 0) (.l 0x1410046000000003000018000000014100460000000030000180000002220020822022000bfffffd)))) (.n (.n (.n (.l 0xe0804300000000180000c0c000060000000070402180000000102004200820200bfffffd) (.l 0xc000060000000030000180000000101004040820080bfffffd)) (.n (.l 0x160c02300000000280000c0c0000600000000a0601180000000100804080820200bfffffd) (.l 0xc000060000000030000180000000102004080820200bfffffd))) (.n (.n (.l 0x60000300000000182000c0c000060000000030400180000000100804200820200bffffb5) (.l 0xc000060000000030000180000000110004400820400bfffffd)) (.n (.l 0xc000060000000000000000000000100004000820000bfffeb5) (.l 0xc000060000000030000180000000120004800822000bfffffd))))) (.n (.n (.n (.n (.l 0xe0804300000000180000c00000000000000070402180000000002000200020200bfffd5d) (.l 0x30000180000000001000040020080bfffd5d)) (.n (.l k37) (.l 0x30000180000000002000080020200bfffd5d))) (.n (.n (.l k37) (.l 0x30000180000000010000400020400bfffd5d)) (.n (.l k37) (.l 0x30000180000000020000800022000bfffd5d)))) (.n (.n (.n (.l 0xe0804300000000180000c0c000060000000070402180000000202008202020200bfffffd) (.l 0xc000060000000030000180000000201008042020080bfffffd)) (.n (.l 0x160c04300000000280000c0c0000600000000a0602180000000202008202020200bfffffd) (.l 0xc000060000000030000180000000202008082020200bfffffd))) (.n (.n (.l 0x60000300000000182000c0c000060000000030400180000000202008202020200bffffb5) (.l 0xc000060000000030000180000000210008402020400bfffffd)) (.n (.l 0xa0000300000000284000c0c000060000000030800180000000202008202020200bffffb5) (.l 0xc000060000000030000180000000220008802022000bfffffd)))))) (.n (.n (.n (.n (.n (.l 0x1c100860e0804307040218180000c1c100860000000070402180000000202020202020200bfffffd) (.l 0x1410006000000003000018000000014100060000000030000180000000201008042020080bfffffd)) (.n (.l k37) (.l 0x1410046000000003000018000000014100460000000030000180000000202020082020200bfffffd))) (.n (.n (.l k37) (.l 0x1410006000000003000018000000014100060000000030000180000000410040404020400bfffffd)) (.n (.l k37) (.l 0x1410046000000003000018000000014100460000000030000180000002020200820022000bfffffd)))) (.n (.n (.n (.l 0xe0804300000000180000c14000060000000070402180000001002040202020200bfffffd) (.l 0xc000060000000030000180000001001040040420080bfffffd)) (.n (.l 0x1000040000020000bfffe95) (.l 0xc000060000000030000180000001002040080820200bfffffd))) (.n (.n (.l 0x1000040000020000bfffe95) (.l 0xc000060000000030000180000001010040404020400bfffffd)) (.n (.l 0x60000300000000182000c14100060000000030a00180000001004040404020400bffff95) (.l 0xc000060000000030000180000001020040808022000bfffffd))))) (.n (.n (.n (.n (.l 0xe0804300000000180000c00000000000000070402180000000002000200020200bfffd5d) (.l 0x7b007a74820002048a000a14820002047e803e3c820002048600060c82000204201008042020080bfffffe)) (.n (.l k37) (.l 0x30000180000000002000080020200bfffd5d))) (.n (.n (.l k37) (.l 0x30000180000000010000400020400bfffd5d)) (.n (.l k37) (.l 0x30000180000000020000800022000bfffd5d)))) (.n (.n (.n (.l 0xe1004300000000180000c24200860000000050802180000002002080202020200bfffffd) (.l 0xc000060000000030000180000002001080041020080bfffffd)) (.n (.l 0x2000080000020000bfffe95) (.l 0xc000060000000030000180000002002080082020200bfffffd))) (.n (.n (.l 0x2000080000020000bfffe95) (.l 0xc000060000000030000180000002010080410020400bfffffd)) (.n (.l 0x60000300000000182000c14000060000000050400180000002020082020022000bffffb5) (.l 0xc000060000000030000180000002020080820022000bfffffd)))))))))
private def tr9 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1c1000a00000000704002800000001c1000a0e0800503000018180000c4100404040404043fffffd)) (.n (.l k1) (.l 0x1c1008600000000704021800000001c100860e0804303000018180000e0202008202020203fffffd)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x14000060a0000303000018180000c1100044040404043fffffd)) (.n (.l k28) (.l 0x14000060a0000303000018180000c1200048202020203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x3000018180000c0100004000004043fffd4d)) (.n (.l k1) (.l 0x3000018180000c0200008000020203fffd4d)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x3000018180000c2100084000004043ffffcd)) (.n (.l k29) (.l 0x3000018180000c2200088000020203ffffcd)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1410006000000003000018000000014100060a0800303000018180000c4100404040404043fffffd)) (.n (.l k1) (.l 0x1410046000000003000018000000014100460a0802303000018180000e0202008202020203fffffd)))) (.n (.n (.n (.l k42) (.l 0xc0000606000030000000000000010010400404040003fffff1)) (.n (.l k42) (.l 0xc00006060000305000018280000d002040080808080bfffffd))) (.n (.n (.l k42) (.l k100)) (.n (.l 0x60000300000000182000c14100060a08003030a0018185000d0040404040404043ffff81) (.l 0xc00006060000303000018180000d0200408080820203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x3000018180000c0100004000004043fffd4d)) (.n (.l k1) (.l 0x3000018180000c0200008000020203fffd4d)))) (.n (.n (.n (.l k43) (.l 0xc0000606000030000000000000020010800410100003fffff1)) (.n (.l k43) (.l 0xc00006060000305000018280000e0020800820202023fffffd))) (.n (.n (.l k43) (.l 0xc00006060000303000018180000e0100804101004043fffffd)) (.n (.l 0x60000300000000182000c14000060a0000305040018282000e0200820202020203ffffb1) (.l k101))))))) (.n (.n (.n (.n (.n (.n (.l k30) (.l 0x14100060000000030000180000000141000600000000300001800000000410040441004043fffffd)) (.n (.l k30) (.l 0x14100460000000030000180000000141004600000000300001800000000820080901010043fffffd))) (.n (.n (.l k30) (.l 0x14100060000000030000180000000141000600000000300001800000004100404041004043fffffd)) (.n (.l k30) (.l 0x14100460000000030000180000000141004600000000300001800000020200808201020043fffffd)))) (.n (.n (.n (.l 0xc0000600000000000000000000001000040041000043fffeb5) (.l 0xc0000600000000300001800000001010040441004043fffffd)) (.n (.l 0xe0800300000000180000c0c0000600000000704001800000001004040441004043fffffd) (.l 0xc0000600000000300001800000001020040841010043fffffd))) (.n (.n (.l 0x6000030000000000000000c0000600000000000000000000001040040041000043ffffb5) (.l 0xc0000600000000300001800000001100044041004043fffffd)) (.n (.l 0xc0000600000000000000000000001000040041000043fffeb5) (.l 0xc0000600000000300001800000001200048041020043fffffd))))) (.n (.n (.n (.n (.l k30) (.l 0x300001800000000010000401004043fffd5d)) (.n (.l k30) (.l 0x300001800000000020000801010043fffd5d))) (.n (.n (.l k30) (.l 0x300001800000000100004001004043fffd5d)) (.n (.l k30) (.l 0x300001800000000200008001020043fffd5d)))) (.n (.n (.n (.l 0xc0000600000000000000000000002000080101000043fffeb5) (.l 0xc0000600000000300001800000002010080501004043fffffd)) (.n (.l 0xe0802300000000180000c0c0000600000000704011800000002008080901010043fffffd) (.l 0xc0000600000000300001800000002020080901010043fffffd))) (.n (.n (.l 0x6000030000000000000000c0000600000000000000000000002100080101000043ffffb5) (.l 0xc0000600000000300001800000002100084101004043fffffd)) (.n (.l 0xa0000300000000184000c0c0000600000000510001800000002100090901010843ffffb5) (.l 0xc0000600000000300001800000002200088101020043fffffd)))))) (.n (.n (.n (.n (.n (.l k30) (.l 0x14100060000000030000180000000141000600000000300001800000004410400445004043fffffd)) (.n (.l k30) (.l 0x14100460000000030000180000000141004600000000300001800000010821000909010043fffffd))) (.n (.n (.l k30) (.l 0x14100060000000030000180000000141000600000000300001800000004100404041004043fffffd)) (.n (.l k30) (.l 0x14100460000000030000180000000141004600000000300001800000020202008201020043fffffd)))) (.n (.n (.n (.l 0x10000400001000043fffe95) (.l 0xc0000600000000300001800000010010400405004043fffffd)) (.n (.l 0x120c00300000000180000c140000600000000a06001800000010040404041004043fffffd) (.l 0xc0000600000000300001800000010020400809010043fffffd))) (.n (.n (.l 0x10000400001000043fffe95) (.l 0xc0000600000000300001800000010100404041004043fffffd)) (.n (.l 0x60000300000000182000c14100060000000030a001800000010040404041004043ffff95) (.l 0xc0000600000000300001800000010200408081020043fffffd))))) (.n (.n (.n (.n (.l k30) (.l 0x2c3000600000000500001800000001c3000600000000300001800000004010400405004043fffffd)) (.n (.l k30) (.l 0x300001800000000020000801010043fffd5d))) (.n (.n (.l k30) (.l 0x300001800000000100004001004043fffd5d)) (.n (.l k30) (.l 0x300001800000000200008001020043fffd5d)))) (.n (.n (.n (.l 0x20000800001000043fffe95) (.l 0xc0000600000000300001800000020010800411004043fffffd)) (.n (.l 0x180000c000000000000000000000000000020000808001000043fffed5) (.l 0xc0000600000000300001800000020020800821010043fffffd))) (.n (.n (.l 0x20000800001000043fffe95) (.l 0xc0000600000000300001800000020100804101004043fffffd)) (.n (.l 0x60000300000000182000c140000600000000504001800000020200820201020043ffffb5) (.l 0xc0000600000000300001800000020200808201020043fffffd)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000a0000000000000000000000141000a00000000300001800000004100004040004003ffff49)) (.n (.l k1) (.l 0)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x14000060a0000303000018180000c1100044004404007fffffd)) (.n (.l k28) (.l 0x14000060a0000303000018180000c1200048012020013fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k98)) (.n (.l k1) (.l k99)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x3000018180000c210008400000400bffffcd)) (.n (.l k29) (.l 0x3000018180000c2200088000020023ffffcd)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x1410006000000003000018000000014100060e0800303000018280000c4100404040404043fffffd)) (.n (.l k1) (.l 0x141004600000000300001800000001410046161004303000018382008e0202008202020203fffffd)))) (.n (.n (.n (.l k91) (.l 0xc0000606000030000000000000010010400404400003fffff1)) (.n (.l 0x82000204960c1204820002048e080a1492080e1c8600060c9218160486100e050040404040404043fffe92) (.l 0xc00006060000305000018280000d002040080840400bfffffd))) (.n (.n (.l k91) (.l k100)) (.n (.l 0x60000300000000182000c14100060600003030a0018182000d0040404040404043ffff91) (.l 0xc00006060000303000018180000d0200408080420103fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k98)) (.n (.l k1) (.l k99)))) (.n (.n (.n (.l k92) (.l 0xc0000606000030000000000000020010800412000003fffff1)) (.n (.l 0x182000c0000000060000300000000182000e0000820002000203fffe91) (.l 0xc00006060000305000018280000e0020800822020023fffffd))) (.n (.n (.l k92) (.l 0xc00006060000303000018180000e0100804102004083fffffd)) (.n (.l 0x60000300000000182000c1400006060000305040018182000e0200820202020203ffffb1) (.l k101))))))) (.n (.n (.n (.n (.n (.n (.l k32) (.l 0x14100460000000030000180000000141004600000000300001800000001010100482008083fffffd)) (.n (.l k32) (.l 0x14100460000000030000180000000141004600000000300001800000002020200a02020083fffffd))) (.n (.n (.l k32) (.l 0x14100460000000030000180000000141004600000000300001800000004101004042004083fffffd)) (.n (.l k32) (.l 0x14100460000000030000180000000141004600000000300001800000020202008202020083fffffd)))) (.n (.n (.n (.l 0xc0000600000000000000000000001000040082000083fffeb5) (.l 0xc0000600000000300001800000001010040482008083fffffd)) (.n (.l 0xe0804300000000180000c0c0000600000000704021800000001010041082008083fffffd) (.l 0xc0000600000000300001800000001020040882020083fffffd))) (.n (.n (.l 0x60000300000000184000c0c0000600000000308001800000001080048082008083ffffb5) (.l 0xc0000600000000300001800000001100044082004083fffffd)) (.n (.l 0xc0000600000000000000000000001000040082000083fffeb5) (.l 0xc0000600000000300001800000001200048082020083fffffd))))) (.n (.n (.n (.n (.l k32) (.l 0x300001800000000010000402008083fffd5d)) (.n (.l k32) (.l 0x300001800000000020000802020083fffd5d))) (.n (.n (.l k32) (.l 0x300001800000000100004002004083fffd5d)) (.n (.l k32) (.l 0x300001800000000200008002020083fffd5d)))) (.n (.n (.n (.l 0xc0000600000000000000000000002000080202000083fffeb5) (.l 0xc0000600000000300001800000002010080602008083fffffd)) (.n (.l 0xe0804300000000180000c0c0000600000000704021800000002020082202020083fffffd) (.l 0xc0000600000000300001800000002020080a02020083fffffd))) (.n (.n (.l 0x60000300000000184000c0c00006000000003080018000000022000a0202020083ffffb5) (.l 0xc0000600000000300001800000002100084202004083fffffd)) (.n (.l 0xa0000300000000184000c0c00006000000007080018000000022000a2202020083ffffb5) (.l 0xc0000600000000300001800000002200088202020083fffffd)))))) (.n (.n (.n (.n (.n (.l k32) (.l 0x14100060000000030000180000000141000600000000300001800000009010800492008083fffffd)) (.n (.l k32) (.l 0x14100460000000030000180000000141004600000000300001800000022022000a22020083fffffd))) (.n (.n (.l k32) (.l 0x14100060000000030000180000000141000600000000300001800000004100404042004083fffffd)) (.n (.l k32) (.l 0x14100460000000030000180000000141004600000000300001800000020202008202020083fffffd)))) (.n (.n (.n (.l 0x10000400002000083fffe95) (.l 0xc0000600000000300001800000010010400406008083fffffd)) (.n (.l 0x120c04300000000180000c140000600000000a06021800000010040410102010083fffffd) (.l 0xc000060000000030000180000001002040080a020083fffffd))) (.n (.n (.l 0x10000400002000083fffe95) (.l 0xc0000600000000300001800000010100404042004083fffffd)) (.n (.l 0x60000300000000182000c14100060000000030a001800000010040404042004083ffff95) (.l 0xc0000600000000300001800000010200408082020083fffffd))))) (.n (.n (.n (.n (.l k32) (.l 0x500001800000001c0000600000000300001800000000010800412008083fffdfd)) (.n (.l k32) (.l 0x300001800000000020000802020083fffd5d))) (.n (.n (.l k32) (.l 0x300001800000000100004002004083fffd5d)) (.n (.l k32) (.l 0x300001800000000200008002020083fffd5d)))) (.n (.n (.n (.l 0x20000800002000083fffe95) (.l 0xc0000600000000300001800000020010800412008083fffffd)) (.n (.l 0x180000c000000000000000000000000000020000820002000083fffed5) (.l 0xc0000600000000300001800000020020800822020083fffffd))) (.n (.n (.l 0x20000800002000083fffe95) (.l 0xc0000600000000300001800000020100804102004083fffffd)) (.n (.l 0x60000300000000182000c140000600000000504001800000020200820202020083ffffb5) (.l 0xc0000600000000300001800000020200808202020083fffffd)))))))))
private def tr10 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l k33) (.l k70)) (.n (.l k33) (.l k71)))) (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l 0x1000040100004003fffea9) (.l k70)) (.n (.l 0) (.l k71))))) (.n (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l k33) (.l k70)) (.n (.l k33) (.l k71)))) (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l 0x2000080100004003fffea9) (.l k70)) (.n (.l 0x60000300000000182000c00000000a0800300000000087100c210009090108410bffffa9) (.l k71)))))) (.n (.n (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l k33) (.l k70)) (.n (.l k33) (.l k71)))) (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l 0x10000400100004003fffea9) (.l k70)) (.n (.l 0x820002048600060c820002047a180e14820002047a1c121c820002048c301e050040404100404043ffffaa) (.l k71))))) (.n (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l k33) (.l k70)) (.n (.l k33) (.l k71)))) (.n (.n (.n (.l k40) (.l k68)) (.n (.l k40) (.l k69))) (.n (.n (.l 0x20000800100004003fffea9) (.l k70)) (.n (.l 0x60000300000000182000c00000000a0800300000000184000e0200820102004203ffffa9) (.l k71))))))) (.n (.n (.n (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18)))) (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))))) (.n (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18)))) (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18)))))) (.n (.n (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18)))) (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))))) (.n (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18)))) (.n (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18))) (.n (.n (.l k18) (.l k18)) (.n (.l k18) (.l k18)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k41) (.l k41)) (.n (.l k41) (.l k41))) (.n (.n (.l k41) (.l k41)) (.n (.l k41) (.l k41)))) (.n (.n (.n (.l k72) (.l k72)) (.n (.l k72) (.l k72))) (.n (.n (.l k72) (.l k72)) (.n (.l k72) (.l k72))))) (.n (.n (.n (.n (.l k41) (.l k41)) (.n (.l k41) (.l k41))) (.n (.n (.l k41) (.l k41)) (.n (.l k41) (.l k41)))) (.n (.n (.n (.l k73) (.l k73)) (.n (.l k73) (.l k73))) (.n (.n (.l k73) (.l k73)) (.n (.l k73) (.l k73)))))) (.n (.n (.n (.n (.n (.l k102) (.l 0x10000500004001fdfd69)) (.n (.l k102) (.l 0x20000900004001fdfd69))) (.n (.n (.l k33) (.l 0x3000018000000000000000a0000300000000284000c0100404100404041fdfdf9)) (.n (.l k33) (.l 0x1410046000000003000018000000000000000a000030000000028620160202008102004203fffff9)))) (.n (.n (.n (.l k74) (.l k74)) (.n (.l k74) (.l k74))) (.n (.n (.l k74) (.l k74)) (.n (.l k74) (.l k74))))) (.n (.n (.n (.n (.l k102) (.l 0x3000018000000000000000a0000300000000284000c0010400500404041fdfdf9)) (.n (.l k102) (.l 0x3000018000000000000000a0000300000000284000c0021000901004101fdfdf9))) (.n (.n (.l k33) (.l 0x100004100004001fdfd69)) (.n (.l k33) (.l 0x200008100004003fffd69)))) (.n (.n (.n (.l k75) (.l k75)) (.n (.l k75) (.l k75))) (.n (.n (.l k75) (.l k75)) (.n (.l k75) (.l k75))))))) (.n (.n (.n (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19)))) (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))))) (.n (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19)))) (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19)))))) (.n (.n (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19)))) (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))))) (.n (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19)))) (.n (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19))) (.n (.n (.l k19) (.l k19)) (.n (.l k19) (.l k19)))))))))
private def tr11 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k33) (.l 0xc000060000000000000000000000000000000000000000000000000000410000500004003ffff69)) (.n (.l k33) (.l 0xc000060000000000000000000000000000000000000000000000000000820000900004003ffff69))) (.n (.n (.l k33) (.l 0xc00006000000007040018000000000000000e0800300000000180000c4100404100404043fffffd)) (.n (.l k33) (.l 0xc00006000000007040218000000000000000e0804300000000180000c8202008102004203fffffd)))) (.n (.n (.n (.l 0x1000040100004003fffea9) (.l 0x1010040500004003ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000001004040100004003ffffa9) (.l 0x1020040900004003ffffe9))) (.n (.n (.l 0x1000040100004003fffea9) (.l 0xa0000300000000180000c1100044100404043fffffd)) (.n (.l 0) (.l 0xa0000300000000180000c1200048102004203fffffd))))) (.n (.n (.n (.n (.l k33) (.l 0x10000500004003fffd69)) (.n (.l k33) (.l 0x20000900004003fffd69))) (.n (.n (.l k33) (.l 0x180000c0100004100004043fffd6d)) (.n (.l k33) (.l 0x180000c0200008100004203fffd6d)))) (.n (.n (.n (.l 0x2000080100004003fffea9) (.l 0x2010080500004003ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000002008080100004003ffffa9) (.l 0x2020080900004003ffffe9))) (.n (.n (.l 0x2000080100004003fffea9) (.l 0x180000c2100084100004043ffffed)) (.n (.l 0x60000300000000182000c0000000000000000000000284000c210009090000410bffffa9) (.l 0x180000c2200088100004203ffffed)))))) (.n (.n (.n (.n (.n (.l k33) (.l 0x10000500004003fffd69)) (.n (.l k33) (.l 0x20000900004003fffd69))) (.n (.n (.l k33) (.l 0x1410006000000003000018000000000000000a0800300000000180000c4100404100404043fffffd)) (.n (.l k33) (.l 0x1410046000000003000018000000000000000a0802300000000180000e0202008102004203fffffd)))) (.n (.n (.n (.l 0x10000400100004003fffea9) (.l 0x6000030000000000000010010400500044003fffff9)) (.n (.l 0x600003000000000000000000000000000000000000000000010040400100004003ffffa9) (.l 0x60000300000000280000d002040090008400bfffffd))) (.n (.n (.l 0x10000400100004003fffea9) (.l 0x60000300000000180000d0100404100404043fffffd)) (.n (.l 0x60000300000000182000c00000000a0800300000000185000d0040404100404043ffffa9) (.l 0x60000300000000180000d0200408100804203fffffd))))) (.n (.n (.n (.n (.l k33) (.l 0x1c20006000000003000018000000000000000a100030000000000000004010400500044003fffff9)) (.n (.l k33) (.l 0x1c20046000000003000018000000000000000a1002300000000384008d002100090008400bfffffd))) (.n (.n (.l k33) (.l 0x180000c0100004100004043fffd6d)) (.n (.l k33) (.l 0x180000c0200008100004203fffd6d)))) (.n (.n (.n (.l 0x20000800100004003fffea9) (.l 0x6000030000000000000020010800500104003fffff9)) (.n (.l 0x60000300000000203000c00000000a0000300000000283000e0080820100804083ffffb9) (.l 0x60000300000000280000e0020800900204023fffffd))) (.n (.n (.l 0x20000800100004003fffea9) (.l 0x60000300000000180000e0100804101004043fffffd)) (.n (.l 0x60000300000000182000c00000000a0000300000000282000e0200820102004203ffffb9) (.l 0x60000300000000180000e0200808102004203fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20)))) (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))))) (.n (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20)))) (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20)))))) (.n (.n (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20)))) (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))))) (.n (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20)))) (.n (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20))) (.n (.n (.l k20) (.l k20)) (.n (.l k20) (.l k20)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k33) (.l 0xc00006000000007040018000000000000000e0800300000000180000c0410040500404043fffffd)) (.n (.l k33) (.l 0xc00006000000007040218000000000000000e0804300000000180000c0820080901004103fffffd))) (.n (.n (.l k33) (.l 0xc000060000000000000000000000000000000000000000000000000004100004100004003ffff69)) (.n (.l k33) (.l 0xc0000600000000a06011800000000000000160c02300000000280000c8202008100804083fffffd)))) (.n (.n (.n (.l 0x6000030000000000000001000040100404003fffeb9) (.l 0x60000300000000180000c1010040500404043fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1004040500404043ffffb9) (.l 0x60000300000000180000c1020040900404103fffffd))) (.n (.n (.l 0x6000030000000000000001000040100404003fffeb9) (.l 0x60000300000000180000c1100044100404007fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1040044500404047ffffb9) (.l 0x60000300000000180000c1200048100404013fffffd))))) (.n (.n (.n (.n (.l k33) (.l 0x180000c0010000500004043fffd6d)) (.n (.l k33) (.l 0x180000c0020000900004103fffd6d))) (.n (.n (.l k33) (.l 0x100004100004003fffd69)) (.n (.l k33) (.l 0x200008100004003fffd69)))) (.n (.n (.n (.l 0x6000030000000000000002000080101004003fffeb9) (.l 0x60000300000000180000c2010080501004043fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c2008080901004103ffffb9) (.l 0x60000300000000180000c2020080901004103fffffd))) (.n (.n (.l 0xa000030000000000000000000000060000300000000380000c210008010100400bffffb9) (.l 0x60000300000000180000c210008410100400bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c210009090100410bffffb9) (.l 0x60000300000000180000c2200088101004023fffffd)))))) (.n (.n (.n (.n (.n (.l k33) (.l 0x1c2000600000000500001800000000000000121000300000000180000c4410400500404043fffffd)) (.n (.l k33) (.l 0x180000c0020000900004103fffd6d))) (.n (.n (.l k33) (.l 0x1410006000000003000018000000000000000e0800300000000280000c4100404100404043fffffd)) (.n (.l k33) (.l 0x141004600000000300001800000000000000161004300000000382008e0202008102004203fffffd)))) (.n (.n (.n (.l 0x6000030000000000000010000400100404003fffeb9) (.l 0x60000300000000180000d0010400500404043fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0040404100404043ffffb9) (.l 0x60000300000000180000d0020400900404103fffffd))) (.n (.n (.l 0x6000030000000000000010000400100404003fffeb9) (.l 0x60000300000000180000d0100404100404043fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0040404100404043ffffb9) (.l 0x60000300000000180000d0200408100404103fffffd))))) (.n (.n (.n (.n (.l k33) (.l 0x1c20006000000003000018000000000000000e1000300000000180000c4010400500404043fffffd)) (.n (.l k33) (.l 0x1c20046000000003000018000000000000000e1002300000000180000d0021000901004103fffffd))) (.n (.n (.l k33) (.l 0x100004100004003fffd69)) (.n (.l k33) (.l 0x200008100004003fffd69)))) (.n (.n (.n (.l 0x6000030000000000000020000800102004003fffeb9) (.l 0x60000300000000180000e0010800502004043fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0080820102004203ffffb9) (.l 0x60000300000000180000e0020800902004103fffffd))) (.n (.n (.l 0x6000030000000000000020000800102004003fffeb9) (.l 0x60000300000000180000e0100804102004083fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0200820102004203ffffb9) (.l 0x60000300000000180000e0200808102004203fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21)))) (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))))) (.n (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21)))) (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21)))))) (.n (.n (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21)))) (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))))) (.n (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21)))) (.n (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21))) (.n (.n (.l k21) (.l k21)) (.n (.l k21) (.l k21)))))))))
private def tr12 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x140000600000000300001800000001100044004000403ffffe9)) (.n (.l k28) (.l 0x140000600000000300001800000001200048010001003ffffe9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x300001800000002100084000000803ffffc9)) (.n (.l k29) (.l 0x300001800000002200088000002003ffffc9)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000600000000300001800000001c100060e080030500001838200144100404040404043fffff9)) (.n (.l k1) (.l 0x141004600000000300001800000002c20086121004307040118384010e0202008202020203fffff9)))) (.n (.n (.n (.l k103) (.l 0xc000060a000030000000000000010010400440040003ffffe1)) (.n (.l 0x6080050000000000000000c0000600000000304002800000010040400040004003fffea1) (.l 0xc000060e00003050000183880015002040084008400bfffff9))) (.n (.n (.l k103) (.l k96)) (.n (.l 0x820002048600060c820002047a180e148600060c82241a047a180e14883012050040404040404043ffffa2) (.l 0xc000060a0000303000018282008d0200408040810203fffff9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k104) (.l 0xc000060a000030000000000000020010800600100003ffffe1)) (.n (.l 0x8200020490080a14820002048c1a16048600060c9e1012248e0e0e049a221e060200820202020203fffea2) (.l 0xc000060e0000305000018388008e0020800a00220023fffff9))) (.n (.n (.l k104) (.l 0xc000060a0000303000018282000e0100804201008043fffff9)) (.n (.l 0x60000300000000182000c0c000060a0800303040018184000e0200820202020203ffffa1) (.l k97))))))) (.n (.n (.n (.n (.n (.n (.l 0x3000018180000c000000000000000000000000000000000040400100007fffcd5) (.l 0x30000180000000000000000000000000000000000000010040400100007fffdd5)) (.n (.l 0x30000180000000000000000000000000000000000000000040000100007fffc95) (.l 0x30000180000000000000000000000000000000000000020040800100007fffdd5))) (.n (.n (.l 0xa00003030000182820014000000000000000000000000000000004040400100007fffd95) (.l 0x1c200060000000030000180000000242000600000000500001800000000500044004100407fffffd)) (.n (.l 0x30000180000000000000000000000000000000000000000040000100007fffc95) (.l 0x30000180000000000000000000000000000000000000200048000100007fffdd5)))) (.n (.n (.n (.l 0x180000c000000000000000000000000000001000040400100007fffed5) (.l 0x1010040400100007ffffd5)) (.n (.l 0x1000040000100007fffe95) (.l 0x1020040800100007ffffd5))) (.n (.n (.l 0x60000300000000182000c000000000000000000000000000001004040400100007ffff95) (.l 0x140000600000000300001800000001100044004100407fffffd)) (.n (.l 0x1000040000100007fffe95) (.l 0x140000600000000300001800000001200048010101007fffffd))))) (.n (.n (.n (.n (.l 0x180000c000000000000000000000000000000000000400100007fffc55) (.l 0x10000400100007fffd55)) (.n (.l k36) (.l 0x20000800100007fffd55))) (.n (.n (.l k36) (.l 0x100004000100007fffd55)) (.n (.l k36) (.l 0x200008000100007fffd55)))) (.n (.n (.n (.l 0x180000c000000000000000000000000000002000080400100007fffed5) (.l 0x2010080400100007ffffd5)) (.n (.l 0x2000080000100007fffe95) (.l 0x2020080800100007ffffd5))) (.n (.n (.l 0x60000300000000182000c000000000000000000000000000002010080400100007ffff95) (.l 0x300001800000002100084000100807ffffdd)) (.n (.l 0x2000080000100007fffe95) (.l 0x300001800000002200088000102007ffffdd)))))) (.n (.n (.n (.n (.n (.l 0x1c1000a000000005000018180000c000000000000000000000000000000400040400100007fffed5) (.l 0x14100060000000030000180000000000000000000000000000000000000410040400100007ffffd5)) (.n (.l k36) (.l 0x14100460000000030000180000000000000000000000000000000000000420100800100007ffffd5))) (.n (.n (.l k36) (.l 0x141000600000000300001800000001c1000600000000500001800000004100404040104007fffffd)) (.n (.l k36) (.l 0x141004600000000300001800000002c2008600000000704011800000020202008200120007fffffd)))) (.n (.n (.n (.l 0xe0000300000000180000c0c0000600000000000000000000010004400440100007fffef5) (.l 0xc0000600000000000000000000010010400440100007fffff5)) (.n (.l 0x2100050000000018400140c0000600000000108002800000010040404040104007fffeb5) (.l 0xc0000600000000500001800000010020400840104007fffffd))) (.n (.n (.l 0xc0000600000000000000000000010000400040100007fffeb5) (.l 0xc0000600000000300001800000010100404040104007fffffd)) (.n (.l 0x60000300000000182000c0c0000600000000304001800000010040404040104007ffffb5) (.l 0xc0000600000000300001800000010200408040110007fffffd))))) (.n (.n (.n (.n (.l 0x180000c000000000000000000000000000000000000400100007fffc55) (.l 0x10000400100007fffd55)) (.n (.l k36) (.l 0x20000800100007fffd55))) (.n (.n (.l k36) (.l 0x100004000100007fffd55)) (.n (.l k36) (.l 0x200008000100007fffd55)))) (.n (.n (.n (.l 0x180000c0c0000600000000000000000000020000800600100007fffef5) (.l 0xc0000600000000000000000000020010800600100007fffff5)) (.n (.l 0x21000300000000184000c0c0000600000000108001800000020200820200120007fffeb5) (.l 0xc0000600000000500001800000020020800a00120007fffffd))) (.n (.n (.l 0xc0000600000000000000000000020000800200100007fffeb5) (.l 0xc0000600000000300001800000020100804200108007fffffd)) (.n (.l 0x60000300000000182000c0c0000600000000304001800000020200820200120007ffffb5) (.l 0xc0000600000000300001800000020200808200120007fffffd)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x140000612000030300001838400141100044004040407fffff9)) (.n (.l k28) (.l 0x1400006120000303000018384008c1200048010101013fffff9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x300001800000002100084000000803ffffc9)) (.n (.l k29) (.l 0x300001800000002200088000002003ffffc9)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000600000000300001800000001c1000612080030500001848400144100404040404043fffff9)) (.n (.l k1) (.l 0x141004600000000300001800000002c2008622180630704011888c21960202008202020203fffff9)))) (.n (.n (.n (.l 0xc000060a000030000000018200150000400040400043fffea1) (.l 0xc000060a000030000000018200150010400440400043ffffe1)) (.n (.l 0x40c0050000000018300140c00006040c0050306002818300150040404040404043fffea1) (.l 0xc000060e000030500001838200150020400840404043fffff9))) (.n (.n (.l 0xc000060a000030000000018200150000400040400043fffea1) (.l k96)) (.n (.l 0x60000300000000182000c0c0000606080030304001818200150040404040404043ffffa1) (.l 0xc000060a0000303000018282008d0200408040410043fffff9))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l 0xc000060a0000300000000182000e0000800202000203fffea1) (.l 0xc000060a0000300000000182000e0010800602000203ffffe1)) (.n (.l 0x40c00300000000183000c0c00006040c00303060018183000e0200820202020203fffea1) (.l 0xc000060e0000305000018382008e0020800a02020203fffff9))) (.n (.n (.l 0xc000060a0000300000000182000e0000800202000203fffea1) (.l 0xc000060a0000303000018282000e0100804202008203fffff9)) (.n (.l 0x60000300000000182000c0c00006060800303040018182000e0200820202020203ffffa1) (.l k97))))))) (.n (.n (.n (.n (.n (.n (.l 0x3000018180000c00000000000000000000000000000000020200020000bfffcd5) (.l 0x3000018000000000000000000000000000000000000001020040020000bfffdd5)) (.n (.l 0x3000018000000000000000000000000000000000000000020000020000bfffc95) (.l 0x3000018000000000000000000000000000000000000002020080020000bfffdd5))) (.n (.n (.l 0xa0000303000018282008c00000000000000000000000000000002020200020000bfffd95) (.l 0x1c00006000000003000018000000000000000000000050000180000000210020400020200bffffdd)) (.n (.l 0x3000018000000000000000000000000000000000000000020000020000bfffc95) (.l 0x3000018000000000000000000000000000000000000020020800020000bfffdd5)))) (.n (.n (.n (.l 0x180000c00000000000000000000000000000100004200020000bfffed5) (.l 0x101004040020000bffffd5)) (.n (.l 0x100004000020000bfffe95) (.l 0x102004080020000bffffd5))) (.n (.n (.l 0x60000300000000182000c00000000000000000000000000000100804200020000bffff95) (.l 0x14000060000000030000180000000110004400420040bfffffd)) (.n (.l 0x100004000020000bfffe95) (.l 0x14000060000000030000180000000120004801020100bfffffd))))) (.n (.n (.n (.n (.l 0x180000c00000000000000000000000000000000000200020000bfffc55) (.l 0x1000040020000bfffd55)) (.n (.l k37) (.l 0x2000080020000bfffd55))) (.n (.n (.l k37) (.l 0x10000400020000bfffd55)) (.n (.l k37) (.l 0x20000800020000bfffd55)))) (.n (.n (.n (.l 0x180000c00000000000000000000000000000200008200020000bfffed5) (.l 0x201008040020000bffffd5)) (.n (.l 0x200008000020000bfffe95) (.l 0x202008080020000bffffd5))) (.n (.n (.l 0x60000300000000182000c00000000000000000000000000000202008200020000bffff95) (.l 0x30000180000000210008400020080bffffdd)) (.n (.l 0x200008000020000bfffe95) (.l 0x30000180000000220008800020200bffffdd)))))) (.n (.n (.n (.n (.n (.l 0x1c10086000000005000018180000c00000000000000000000000000000200020200020000bfffed5) (.l 0x1410006000000003000018000000000000000000000000000000000000201008040020000bffffd5)) (.n (.l k37) (.l 0x1410046000000003000018000000000000000000000000000000000000202020080020000bffffd5))) (.n (.n (.l k37) (.l 0x141000600000000300001800000001c100060000000050000180000000410040404020400bfffffd)) (.n (.l k37) (.l 0x141004600000000300001800000002c200860000000070401180000002020200820022000bfffffd)))) (.n (.n (.n (.l 0x161004300000000180000c0c0000600000000b0802180000001002040204020400bfffffd) (.l 0xc000060000000000000000000001001040044020000bfffff5)) (.n (.l 0x120800300000000280000c0c000060000000090400180000001004040404020400bfffffd) (.l 0xc000060000000050000180000001002040084020400bfffffd))) (.n (.n (.l 0xc000060000000000000000000001000040004020000bfffeb5) (.l 0xc000060000000030000180000001010040404020400bfffffd)) (.n (.l 0x60000300000000182000c0c000060000000030400180000001004040404020400bffffb5) (.l 0xc000060000000030000180000001020040804021000bfffffd))))) (.n (.n (.n (.n (.l 0x180000c00000000000000000000000000000000000200020000bfffc55) (.l 0x1000040020000bfffd55)) (.n (.l k37) (.l 0x2000080020000bfffd55))) (.n (.n (.l k37) (.l 0x10000400020000bfffd55)) (.n (.l k37) (.l 0x20000800020000bfffd55)))) (.n (.n (.n (.l 0x180000c0c000060000000070000180000002000080220022000bfffefd) (.l 0xc000060000000000000000000002001080060020000bfffff5)) (.n (.l 0x120804300000000280000c0c000060000000090402180000002020082020022000bfffffd) (.l 0xc0000600000000500001800000020020800a0022000bfffffd))) (.n (.n (.l 0xc000060000000000000000000002000080020020000bfffeb5) (.l 0xc000060000000030000180000002010080420020800bfffffd)) (.n (.l 0x60000300000000182000c0c000060000000030400180000002020082020022000bffffb5) (.l 0xc000060000000030000180000002020080820022000bfffffd)))))))))
private def tr13 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x9e1c2234820002048a181a2482000204ac26363ca80e1e2c8e181e2c8600060c4100404040404043fffffe)) (.n (.l k1) (.l 0x7040218000000000000000e0804300000000180000c0202008002000203fffdd5)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x14000060a0000303000018180000c1100044004400443fffffd)) (.n (.l k28) (.l 0x14000060a0000303000018180000c1200048012001203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k94)) (.n (.l k1) (.l k95)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x3000018180000c2100084000000843ffffcd)) (.n (.l k29) (.l 0x3000018180000c2200088000002203ffffcd)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000600000000300001800000001c100060a0800305000018180000c4100404040404043fffffd)) (.n (.l k1) (.l 0x141004600000000300001800000002c200860a0802307040118180000e0202008202020203fffffd)))) (.n (.n (.n (.l k103) (.l 0xc0000606000030000000000000010010400440040003fffff1)) (.n (.l 0x6080050000000000000000c0000600000000304002800000010040400040004003fffea1) (.l 0xc00006060000305000018280000d002040084008400bfffffd))) (.n (.n (.l k103) (.l k100)) (.n (.l 0x60000300000000182000c0c000060a0800303040018185000d0040404040404043ffffa1) (.l 0xc00006060000303000018180000d0200408040810203fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k94)) (.n (.l k1) (.l k95)))) (.n (.n (.n (.l k104) (.l 0xc0000606000030000000000000020010800600100003fffff1)) (.n (.l 0x820002048e080a1482000204960c12048600060c92080e1c86100e04921816060200820202020203fffea2) (.l 0xc00006060000305000018280000e0020800a00220023fffffd))) (.n (.n (.l k104) (.l 0xc00006060000303000018180000e0100804201008043fffffd)) (.n (.l 0x60000300000000182000c0c000060a0000303040018282000e0200820202020203ffffb1) (.l k101))))))) (.n (.n (.n (.n (.n (.n (.l k30) (.l 0x30000180000000000000000000000000000000000000010040401000043fffdd5)) (.n (.l k30) (.l 0x30000180000000000000000000000000000000000000020080801000043fffdd5))) (.n (.n (.l k30) (.l 0x1c180060000000030000180000000201800600000000500001800000004100404041004043fffffd)) (.n (.l k30) (.l 0x30000180000000000000000000000000000000000000200808001000043fffdd5)))) (.n (.n (.n (.l 0x1000040001000043fffe95) (.l 0x1010040401000043ffffd5)) (.n (.l 0x180000c000000000000000000000000000001000040401000043fffed5) (.l 0x1020040801000043ffffd5))) (.n (.n (.l 0x6000030000000000000001c0000600000000500001800000001040040005000443ffff95) (.l 0x140000600000000300001800000001100044005000443fffffd)) (.n (.l 0x1000040001000043fffe95) (.l 0x140000600000000300001800000001200048011001043fffffd))))) (.n (.n (.n (.n (.l k30) (.l 0x10000401000043fffd55)) (.n (.l k30) (.l 0x20000801000043fffd55))) (.n (.n (.l k30) (.l 0x100004001000043fffd55)) (.n (.l k30) (.l 0x200008001000043fffd55)))) (.n (.n (.n (.l 0x2000080001000043fffe95) (.l 0x2010080401000043ffffd5)) (.n (.l 0x180000c000000000000000000000000000002000080801000043fffed5) (.l 0x2020080801000043ffffd5))) (.n (.n (.l 0x600003000000000000000000000000000000500001800000002100080001000843ffff95) (.l 0x300001800000002100084001000843ffffdd)) (.n (.l 0x2000080001000043fffe95) (.l 0x300001800000002200088001002043ffffdd)))))) (.n (.n (.n (.n (.n (.l k30) (.l 0x141000600000000300001800000001c1000600000000000000000000004410400441000043fffff5)) (.n (.l k30) (.l 0))) (.n (.n (.l k30) (.l 0x141000600000000300001800000001c1000600000000500001800000004100404041004043fffffd)) (.n (.l k30) (.l 0x141004600000000300001800000002c2008600000000704011800000020202008201020043fffffd)))) (.n (.n (.n (.l 0xc0000600000000000000000000010000400041000043fffeb5) (.l 0xc0000600000000000000000000010010400441000043fffff5)) (.n (.l 0xe0800300000000180000c0c0000600000000704001800000010040404041004043fffffd) (.l 0xc0000600000000500001800000010020400841004043fffffd))) (.n (.n (.l 0xc0000600000000000000000000010000400041000043fffeb5) (.l 0xc0000600000000300001800000010100404041004043fffffd)) (.n (.l 0x60000300000000182000c0c0000600000000304001800000010040404041004043ffffb5) (.l 0xc0000600000000300001800000010200408041010043fffffd))))) (.n (.n (.n (.n (.l k30) (.l 0x10000401000043fffd55)) (.n (.l k30) (.l 0x20000801000043fffd55))) (.n (.n (.l k30) (.l 0x100004001000043fffd55)) (.n (.l k30) (.l 0x200008001000043fffd55)))) (.n (.n (.n (.l 0xc0000600000000000000000000020000800201000043fffeb5) (.l 0xc0000600000000000000000000020010800601000043fffff5)) (.n (.l 0xe0802300000000180000c0c0000600000000704011800000020200808201020043fffffd) (.l 0xc0000600000000500001800000020020800a01020043fffffd))) (.n (.n (.l 0xc0000600000000000000000000020000800201000043fffeb5) (.l 0xc0000600000000300001800000020100804201008043fffffd)) (.n (.l 0x60000300000000182000c0c0000600000000304001800000020200820201020043ffffb5) (.l 0xc0000600000000300001800000020200808201020043fffffd)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k28) (.l k46)) (.n (.l k28) (.l k47))) (.n (.n (.l k28) (.l 0x14000060a0000303000018180000c1100044004040407fffffd)) (.n (.l k28) (.l 0x14000060a0000303000018180000c1200048010101013fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l k29) (.l k48)) (.n (.l k29) (.l k49))) (.n (.n (.l k29) (.l 0x3000018180000c210008400000080bffffcd)) (.n (.l k29) (.l 0x3000018180000c2200088000002023ffffcd)))))) (.n (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l 0x141000600000000300001800000001c100060e0800305000018280000c4100404040404043fffffd)) (.n (.l k1) (.l 0x141004600000000300001800000002c20086161004307040118382008e0202008202020203fffffd)))) (.n (.n (.n (.l 0xc0000606000030000000000000010000400040400003fffeb1) (.l 0xc0000606000030000000000000010010400440400003fffff1)) (.n (.l 0x6080050000000018200140c0000606000030304002818200150040404040404043fffeb1) (.l 0xc00006060000305000018280000d0020400840404043fffffd))) (.n (.n (.l 0xc0000606000030000000000000010000400040400003fffeb1) (.l k100)) (.n (.l 0x60000300000000182000c0c00006060000303040018182000d0040404040404043ffffb1) (.l 0xc00006060000303000018180000d0200408040410103fffffd))))) (.n (.n (.n (.n (.l k1) (.l k26)) (.n (.l k1) (.l k27))) (.n (.n (.l k1) (.l k44)) (.n (.l k1) (.l k45)))) (.n (.n (.n (.l 0xc0000606000030000000000000020000800202000003fffeb1) (.l 0xc0000606000030000000000000020010800602000003fffff1)) (.n (.l 0x60800300000000182000c0c00006060000303040018182000e0200820202020203fffeb1) (.l 0xc00006060000305000018280000e0020800a02020203fffffd))) (.n (.n (.l 0xc0000606000030000000000000020000800202000003fffeb1) (.l 0xc00006060000303000018180000e0100804202008083fffffd)) (.n (.l 0x60000300000000182000c0c00006060000303040018182000e0200820202020203ffffb1) (.l k101))))))) (.n (.n (.n (.n (.n (.n (.l k32) (.l 0x30000180000000000000000000000000000000000000010100402000083fffdd5)) (.n (.l k32) (.l 0x30000180000000000000000000000000000000000000020200802000083fffdd5))) (.n (.n (.l k32) (.l 0x1c180460000000030000180000000201804600000000500001800000004101004102010083fffffd)) (.n (.l k32) (.l 0x30000180000000000000000000000000000000000000202008002000083fffdd5)))) (.n (.n (.n (.l 0x1000040002000083fffe95) (.l 0x1010040402000083ffffd5)) (.n (.l 0x180000c000000000000000000000000000001000041002000083fffed5) (.l 0x1020040802000083ffffd5))) (.n (.n (.l 0x60000300000000184000c0c2000600000000108001800000001080048012001083ffff95) (.l 0x140000600000000300001800000001100044006000483fffffd)) (.n (.l 0x1000040002000083fffe95) (.l 0x140000600000000300001800000001200048012001083fffffd))))) (.n (.n (.n (.n (.l k32) (.l 0x10000402000083fffd55)) (.n (.l k32) (.l 0x20000802000083fffd55))) (.n (.n (.l k32) (.l 0x100004002000083fffd55)) (.n (.l k32) (.l 0x200008002000083fffd55)))) (.n (.n (.n (.l 0x2000080002000083fffe95) (.l 0x2010080402000083ffffd5)) (.n (.l 0x180000c000000000000000000000000000002000082002000083fffed5) (.l 0x2020080802000083ffffd5))) (.n (.n (.l 0x60000300000000184000c0000000000000001080018000000022000a0002002083ffff95) (.l 0x300001800000002100084002000883ffffdd)) (.n (.l 0x2000080002000083fffe95) (.l 0x300001800000002200088002002083ffffdd)))))) (.n (.n (.n (.n (.n (.l k32) (.l 0x14100060000000030000180000000242000600000000000000000000009010800492000083fffff5)) (.n (.l k32) (.l 0))) (.n (.n (.l k32) (.l 0x141000600000000300001800000001c1000600000000500001800000004100404042004083fffffd)) (.n (.l k32) (.l 0x141004600000000300001800000002c2008600000000704011800000020202008202020083fffffd)))) (.n (.n (.n (.l 0xc0000600000000000000000000010000400042000083fffeb5) (.l 0xc0000600000000000000000000010010400442000083fffff5)) (.n (.l 0xe0804300000000180000c0c0000600000000704021800000010040410042004083fffffd) (.l 0xc0000600000000500001800000010020400842004083fffffd))) (.n (.n (.l 0xc0000600000000000000000000010000400042000083fffeb5) (.l 0xc0000600000000300001800000010100404042004083fffffd)) (.n (.l 0x60000300000000182000c0c0000600000000304001800000010040404042004083ffffb5) (.l 0xc0000600000000300001800000010200408042010083fffffd))))) (.n (.n (.n (.n (.l k32) (.l 0x10000402000083fffd55)) (.n (.l k32) (.l 0x20000802000083fffd55))) (.n (.n (.l k32) (.l 0x100004002000083fffd55)) (.n (.l k32) (.l 0x200008002000083fffd55)))) (.n (.n (.n (.l 0xc0000600000000000000000000020000800202000083fffeb5) (.l 0xc0000600000000000000000000020010800602000083fffff5)) (.n (.l 0xe0804300000000180000c0c0000600000000704021800000020200820202020083fffffd) (.l 0xc0000600000000500001800000020020800a02020083fffffd))) (.n (.n (.l 0xc0000600000000000000000000020000800202000083fffeb5) (.l 0xc0000600000000300001800000020100804202008083fffffd)) (.n (.l 0x60000300000000182000c0c0000600000000304001800000020200820202020083ffffb5) (.l 0xc0000600000000300001800000020200808202020083fffffd)))))))))
private def tr14 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k76) (.l k77)) (.n (.l k105) (.l k78))) (.n (.n (.l k87) (.l k79)) (.n (.l k87) (.l k80)))) (.n (.n (.n (.l k76) (.l k77)) (.n (.l 0x60000300000000000000000000000a0000300000000000000010100002001080033f3f39) (.l k78))) (.n (.n (.l 0x1000040200008003bfbea9) (.l k79)) (.n (.l 0x60000300000000000000000000000a0000300000000284000c1080040200808083bfbfb9) (.l k80))))) (.n (.n (.n (.n (.l k76) (.l k77)) (.n (.l k105) (.l k78))) (.n (.n (.l k87) (.l k79)) (.n (.l k87) (.l k80)))) (.n (.n (.n (.l k76) (.l k77)) (.n (.l 0x60000300000000000000000000000a0000300000000286000c20200002002080233f3f39) (.l k78))) (.n (.n (.l 0x2000080200008003bfbea9) (.l k79)) (.n (.l 0x60000300000000000000000000000a0000300000000284000c2200080202008203bfbfb9) (.l k80)))))) (.n (.n (.n (.n (.n (.l k76) (.l k77)) (.n (.l k31) (.l k78))) (.n (.n (.l k31) (.l k79)) (.n (.l k31) (.l k80)))) (.n (.n (.n (.l k76) (.l k77)) (.n (.l 0x820002048600060c820002047e401e1c820002048a000a14820002047a803a350100404201008043ff3f3a) (.l k78))) (.n (.n (.l 0x10000400200008003fffea9) (.l k79)) (.n (.l 0x60000300000000182000c00000000a0000300000000085100d0040404200408043ffffb9) (.l k80))))) (.n (.n (.n (.n (.l k76) (.l k77)) (.n (.l k31) (.l k78))) (.n (.n (.l k31) (.l k79)) (.n (.l k31) (.l k80)))) (.n (.n (.n (.l k76) (.l k77)) (.n (.l 0x60000300000000000000000000000a0000300000000284000e02000002020082033f3f39) (.l k78))) (.n (.n (.l 0x20000800200008003bfbea9) (.l k79)) (.n (.l 0x60000300000000000000000000000a0000300000000284000e0200800202008203bfbfb9) (.l k80))))))) (.n (.n (.n (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22)))) (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))))) (.n (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22)))) (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22)))))) (.n (.n (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22)))) (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))))) (.n (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22)))) (.n (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22))) (.n (.n (.l k22) (.l k22)) (.n (.l k22) (.l k22)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k105) (.l 0xc00006000000000000000000000000000000a0000300000000184000c10100002001080933f3f39)) (.n (.l k105) (.l 0xc00006000000000000000000000000000000a0000300000000184000c20200002002082233f3f39))) (.n (.n (.l k87) (.l 0x8600060c820002047e401e1c82000204820002048a000a14820002047a803a350100404201008043ff3f3a)) (.n (.l k87) (.l 0xc00006000000000000000000000000000000a0000300000000284000e02000002020082033f3f39)))) (.n (.n (.n (.l k81) (.l k81)) (.n (.l k81) (.l k81))) (.n (.n (.l k81) (.l k81)) (.n (.l k81) (.l k81))))) (.n (.n (.n (.n (.l k82) (.l k82)) (.n (.l k82) (.l k82))) (.n (.n (.l k82) (.l k82)) (.n (.l k82) (.l k82)))) (.n (.n (.n (.l k83) (.l k83)) (.n (.l k83) (.l k83))) (.n (.n (.l k83) (.l k83)) (.n (.l k83) (.l k83)))))) (.n (.n (.n (.n (.n (.l k31) (.l 0x10000600008003fffd69)) (.n (.l k31) (.l 0x20000a00008003fffd69))) (.n (.n (.l k31) (.l 0x1410006000000003000018000000000000000e080030000000038400144100404200408043fffff9)) (.n (.l k31) (.l 0x1410046000000003000018000000000000000e080230000000038820960202008202008203fffff9)))) (.n (.n (.n (.l k84) (.l k84)) (.n (.l k84) (.l k84))) (.n (.n (.l k84) (.l k84)) (.n (.l k84) (.l k84))))) (.n (.n (.n (.n (.l k31) (.l 0x30000180000000000000000000000000000000000000010800600008003fffde9)) (.n (.l k31) (.l 0x30000180000000000000000000000000000000000000022000a00008003fffde9))) (.n (.n (.l k31) (.l 0x100004200008003fffd69)) (.n (.l k31) (.l 0x200008200008003fffd69)))) (.n (.n (.n (.l k85) (.l k85)) (.n (.l k85) (.l k85))) (.n (.n (.l k85) (.l k85)) (.n (.l k85) (.l k85))))))) (.n (.n (.n (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23)))) (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))))) (.n (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23)))) (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23)))))) (.n (.n (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23)))) (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))))) (.n (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23)))) (.n (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23))) (.n (.n (.l k23) (.l k23)) (.n (.l k23) (.l k23)))))))))
private def tr15 : CTree := (.n (.n (.n (.n (.n (.n (.n (.n (.l k31) (.l 0xc000060000000000000000000000000000000000000000000000000001010000600008003ffff69)) (.n (.l k31) (.l 0xc000060000000000000000000000000000000000000000000000000002020000a00008003ffff69))) (.n (.n (.l k31) (.l 0xc00006000000007040018000000000000000e0800300000000180000d0100404200408043fffffd)) (.n (.l k31) (.l 0xc00006000000007040218000000000000000e0804300000000180000e0202008202008203fffffd)))) (.n (.n (.n (.l 0x1000040200008003fffea9) (.l 0x1010040600008003ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000001010040200008003ffffa9) (.l 0x1020040a00008003ffffe9))) (.n (.n (.l 0x1000040200008003fffea9) (.l 0xa0000300000000180000c1100044200408043fffffd)) (.n (.l 0) (.l 0xa0000300000000180000c1200048202008203fffffd))))) (.n (.n (.n (.n (.l k31) (.l 0x10000600008003fffd69)) (.n (.l k31) (.l 0x20000a00008003fffd69))) (.n (.n (.l k31) (.l 0x180000c0100004200008043fffd6d)) (.n (.l k31) (.l 0x180000c0200008200008203fffd6d)))) (.n (.n (.n (.l 0x2000080200008003fffea9) (.l 0x2010080600008003ffffe9)) (.n (.l 0x600003000000000000000000000000000000000000000000002020080200008003ffffa9) (.l 0x2020080a00008003ffffe9))) (.n (.n (.l 0x2000080200008003fffea9) (.l 0x180000c2100084200008043ffffed)) (.n (.l 0x60000300000000182000c0000000000000000000000282000c22000a2200008203ffffa9) (.l 0x180000c2200088200008203ffffed)))))) (.n (.n (.n (.n (.n (.l k31) (.l 0x10000600008003fffd69)) (.n (.l k31) (.l 0x20000a00008003fffd69))) (.n (.n (.l k31) (.l 0x1410006000000003000018000000000000000a0800300000000180000c4100404200408043fffffd)) (.n (.l k31) (.l 0x1410046000000003000018000000000000000a0802300000000180000e0202008202008203fffffd)))) (.n (.n (.n (.l 0x10000400200008003fffea9) (.l 0x6000030000000000000010010400600048003fffff9)) (.n (.l 0x600003000000000000000000000000000000000000000000010100400200008003ffffa9) (.l 0x60000300000000280000d0020400a0008800bfffffd))) (.n (.n (.l 0x10000400200008003fffea9) (.l 0x60000300000000180000d0100404200408043fffffd)) (.n (.l 0x60000300000000182000c00000000a0800300000000185000d0040404200408043ffffa9) (.l 0x60000300000000180000d0200408200808203fffffd))))) (.n (.n (.n (.n (.l k31) (.l 0x3000018000000000000000a000030000000000000000010800600108003fffdf9)) (.n (.l k31) (.l 0x3000018000000000000000a0000300000000380000c0022000a00208023fffdfd))) (.n (.n (.l k31) (.l 0x180000c0100004200008043fffd6d)) (.n (.l k31) (.l 0x180000c0200008200008203fffd6d)))) (.n (.n (.n (.l 0x20000800200008003fffea9) (.l 0x6000030000000000000020010800600108003fffff9)) (.n (.l 0x60000300000000203000c00000000a0000300000000283000e0200820202008203ffffb9) (.l 0x60000300000000280000e0020800a00208023fffffd))) (.n (.n (.l 0x20000800200008003fffea9) (.l 0x60000300000000180000e0100804201008043fffffd)) (.n (.l 0x60000300000000182000c00000000a0000300000000282000e0200820202008203ffffb9) (.l 0x60000300000000180000e0200808202008203fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24)))) (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))))) (.n (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24)))) (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24)))))) (.n (.n (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24)))) (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))))) (.n (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24)))) (.n (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24))) (.n (.n (.l k24) (.l k24)) (.n (.l k24) (.l k24)))))))) (.n (.n (.n (.n (.n (.n (.n (.l k31) (.l 0xc00006000000007040118000000000000000e0802300000000180000c1010100600808083fffffd)) (.n (.l k31) (.l 0xc00006000000007040218000000000000000e0804300000000180000c2020200a02008203fffffd))) (.n (.n (.l k31) (.l 0xc000060000000000000000000000000000000000000000000000000010100004200008003ffff69)) (.n (.l k31) (.l 0xc0000600000000a06021800000000000000160c04300000000280000e0202008202008203fffffd)))) (.n (.n (.n (.l 0x6000030000000000000001000040200808003fffeb9) (.l 0x60000300000000180000c1010040600808083fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1010041200808083ffffb9) (.l 0x60000300000000180000c1020040a00808203fffffd))) (.n (.n (.l 0x6000030000000000000001000040200808003fffeb9) (.l 0x60000300000000180000c1100044200808007fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c1080049200808093ffffb9) (.l 0x60000300000000180000c1200048200808013fffffd))))) (.n (.n (.n (.n (.l k31) (.l 0x180000c0010000600008083fffd6d)) (.n (.l k31) (.l 0x180000c0020000a00008203fffd6d))) (.n (.n (.l k31) (.l 0x100004200008003fffd69)) (.n (.l k31) (.l 0x200008200008003fffd69)))) (.n (.n (.n (.l 0x6000030000000000000002000080202008003fffeb9) (.l 0x60000300000000180000c2010080602008083fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c2020082202008203ffffb9) (.l 0x60000300000000180000c2020080a02008203fffffd))) (.n (.n (.l 0xa0000300000000286000c0000000060000300000000086000c22000a0202008023ffffb9) (.l 0x60000300000000180000c210008420200800bfffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000c22000a2202008223ffffb9) (.l 0x60000300000000180000c2200088202008023fffffd)))))) (.n (.n (.n (.n (.n (.l k31) (.l 0x1c2000600000000500001800000000000000162000300000000180000c9010800600908083fffffd)) (.n (.l k31) (.l 0x180000c0020000a00008203fffd6d))) (.n (.n (.l k31) (.l 0x1410006000000003000018000000000000000e0800300000000280000c4100404200408043fffffd)) (.n (.l k31) (.l 0x141004600000000300001800000000000000161004300000000382008e0202008202008203fffffd)))) (.n (.n (.n (.l 0x6000030000000000000010000400200408003fffeb9) (.l 0x60000300000000180000d0010400600408083fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0100404200408043ffffb9) (.l 0x60000300000000180000d0020400a00408203fffffd))) (.n (.n (.l 0x6000030000000000000010000400200408003fffeb9) (.l 0x60000300000000180000d0100404200408043fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000d0040404200408043ffffb9) (.l 0x60000300000000180000d0200408200408103fffffd))))) (.n (.n (.n (.n (.l k31) (.l 0x300001800000000000000000000000000000180000c0010800600008083fffded)) (.n (.l k31) (.l 0x300001800000000000000000000000000000180000c0022000a00008203fffded))) (.n (.n (.l k31) (.l 0x100004200008003fffd69)) (.n (.l k31) (.l 0x200008200008003fffd69)))) (.n (.n (.n (.l 0x6000030000000000000020000800202008003fffeb9) (.l 0x60000300000000180000e0010800602008083fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0200820202008203ffffb9) (.l 0x60000300000000180000e0020800a02008203fffffd))) (.n (.n (.l 0x6000030000000000000020000800202008003fffeb9) (.l 0x60000300000000180000e0100804202008083fffffd)) (.n (.l 0x60000300000000182000c0000000060000300000000182000e0200820202008203ffffb9) (.l 0x60000300000000180000e0200808202008203fffffd))))))) (.n (.n (.n (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25)))) (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))))) (.n (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25)))) (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25)))))) (.n (.n (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25)))) (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))))) (.n (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25)))) (.n (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25))) (.n (.n (.l k25) (.l k25)) (.n (.l k25) (.l k25)))))))))



set_option maxHeartbeats 1000000 in
lemma ok_tr0 : checkTree 0 8 tr0 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr1 : checkTree 256 8 tr1 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr2 : checkTree 512 8 tr2 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr3 : checkTree 768 8 tr3 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr4 : checkTree 1024 8 tr4 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr5 : checkTree 1280 8 tr5 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr6 : checkTree 1536 8 tr6 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr7 : checkTree 1792 8 tr7 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr8 : checkTree 2048 8 tr8 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr9 : checkTree 2304 8 tr9 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr10 : checkTree 2560 8 tr10 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr11 : checkTree 2816 8 tr11 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr12 : checkTree 3072 8 tr12 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr13 : checkTree 3328 8 tr13 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr14 : checkTree 3584 8 tr14 = true := rfl
set_option maxHeartbeats 1000000 in
lemma ok_tr15 : checkTree 3840 8 tr15 = true := rfl


lemma exp_le_targetBound (n : ℕ) (hn : 0 < n) :
    2 ^ (n + 2) - 3 ≤ targetBound n := by
  unfold targetBound
  by_cases hlt : n < 5
  · simp only [hlt, ↓reduceIte]; interval_cases n <;> decide
  · simp only [hlt, ↓reduceIte]; exact le_rfl

lemma quad1447_le_targetBound (n : ℕ) :
    2 * (n + 2) ^ 2 - 1 ≤ targetBound n := by
  unfold targetBound
  by_cases hlt : n < 5
  · simp only [hlt, ↓reduceIte]; exact le_rfl
  · simp only [hlt, ↓reduceIte]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
    have hdom : ∀ j : ℕ, 2 * (j + 7) * (j + 7) + 2 ≤ 2 ^ (j + 7) := by
      intro j; induction j with
      | zero => decide
      | succ j ih =>
        have hlin : ∀ m : ℕ, 4 * m + 30 ≤ 2 ^ (m + 7) := by
          intro m; induction m with
          | zero => decide
          | succ m ihm => rw [show m + 1 + 7 = (m + 7) + 1 by omega, Nat.pow_succ]; omega
        have hl := hlin j
        have hexp : 2 * (j + 1 + 7) * (j + 1 + 7) + 2 =
            (2 * (j + 7) * (j + 7) + 2) + (4 * j + 30) := by ring
        rw [hexp, show j + 1 + 7 = (j + 7) + 1 by omega, Nat.pow_succ]; omega
    have hd := hdom j
    have hsq : 2 * (j + 5 + 2) ^ 2 = 2 * (j + 7) * (j + 7) := by ring
    rw [hsq, show j + 5 + 2 = j + 7 by omega]
    omega

lemma skipped_rule_sound {r n input k : ℕ}
    (hskip : isSkippedRule r = true)
    (hn : 0 < n) (hfits : fits n input)
    (hrun : Runs r ⟨false, [], input⟩ k none) :
    k ≤ targetBound n := by
  have hinp : input < 2 ^ n := hfits.2
  have hr_or :
      r = 378 ∨ r = 1351 ∨ r = 1447 ∨
      r = 425 ∨ r = 441 ∨ r = 2205 ∨ r = 2207 ∨ r = 3427 ∨ r = 3854 ∨
      r = 2574 ∨ r = 2830 ∨ r = 1507 ∨ r = 3555 ∨ r = 2183 ∨ r = 2246 ∨ r = 2242 ∨ r = 2439 := by
    unfold isSkippedRule at hskip
    simp only [Bool.or_eq_true, V11SoundTest.beq_eq_decide, decide_eq_true_eq] at hskip
    tauto
  have hr8_all := ok_r8_all
  simp only [Bool.and_eq_true] at hr8_all
  rcases hr8_all with ⟨⟨⟨⟨⟨h425, h441⟩, h2205⟩, h2207⟩, h3427⟩, h3854⟩
  rcases hr_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans ((allOnesWorst_378 n).2 input hfits k hrun) (exp_le_targetBound n hn)
  · exact le_trans ((allOnesWorst_1351 n).2 input hfits k hrun) (exp_le_targetBound n hn)
  · exact le_trans ((allOnesWorst_1447 n).2 input hfits k hrun) (quad1447_le_targetBound n)
  · exact checkR8Lin_sound h425 hn hinp hrun
  · exact checkR8Lin_sound h441 hn hinp hrun
  · exact checkR8Lin_sound h2205 hn hinp hrun
  · exact checkR8Lin_sound h2207 hn hinp hrun
  · exact checkR8Lin_sound h3427 hn hinp hrun
  · exact checkR8Lin_sound h3854 hn hinp hrun
  · exact bound_2574_2830 (Or.inl rfl) hn hinp hrun
  · exact bound_2574_2830 (Or.inr rfl) hn hinp hrun
  · exact bound_1507 hn hinp hrun
  · exact bound_3555 hn hinp hrun
  · exact bound_2183 hn hinp hrun
  · exact bound_2246 hn hinp hrun
  · exact bound_2242 hn hinp hrun
  · exact bound_2439 hn hinp hrun

lemma checkCert_sound {r cert n input k : ℕ}
    (hchk : checkCert r cert = true)
    (hn : 0 < n) (hfits : fits n input)
    (hrun : Runs r ⟨false, [], input⟩ k none) :
    k ≤ targetBound n := by
  unfold checkCert at hchk
  dsimp only [] at hchk
  have hm_lt : Nat.land cert 3 < 4 := by rw [land_eq_mod_4]; omega
  set mode := Nat.land cert 3
  interval_cases mode
  · exact skipped_rule_sound hchk hn hfits hrun
  · exact checkPoly_sound hchk hn hfits.2 hrun
  · exact checkExp_sound hchk hn hfits.2 hrun
  · cases hchk

lemma rule_cert_exists {r : ℕ} (hr : r < 4096) : ∃ cert, checkCert r cert = true := by
  have hblk : r / 256 < 16 := by omega
  have hlo : (r / 256) * 256 ≤ r := Nat.div_mul_le_self r 256
  have hhi : r < (r / 256) * 256 + 2 ^ 8 := by norm_num; omega
  set blk := r / 256
  interval_cases blk
  · exact checkTreeWith_sound 8 0 tr0 ok_tr0 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 256 tr1 ok_tr1 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 512 tr2 ok_tr2 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 768 tr3 ok_tr3 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 1024 tr4 ok_tr4 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 1280 tr5 ok_tr5 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 1536 tr6 ok_tr6 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 1792 tr7 ok_tr7 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 2048 tr8 ok_tr8 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 2304 tr9 ok_tr9 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 2560 tr10 ok_tr10 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 2816 tr11 ok_tr11 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 3072 tr12 ok_tr12 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 3328 tr13 ok_tr13 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 3584 tr14 ok_tr14 r (by omega) (by omega)
  · exact checkTreeWith_sound 8 3840 tr15 ok_tr15 r (by omega) (by omega)

lemma fits_all_ones (n : ℕ) (hn : 0 < n) : fits n (2 ^ n - 1) := by
  have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  refine ⟨?_, by omega⟩
  by_cases hn1 : n = 1
  · exact Or.inl hn1
  · right
    have hp1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by decide)
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
      ring
    omega

theorem main_proof : ∀ n : ℕ, 0 < n →
    allOnesWorst 378 n (2 ^ (n + 2) - 3) ∧
    allOnesWorst 1351 n (2 ^ (n + 2) - 3) ∧
    allOnesWorst 1447 n (2 * (n + 2) ^ 2 - 1) ∧
    IsGreatest (haltingTimes n) (if n < 5 then 2 * (n + 2) ^ 2 - 1 else 2 ^ (n + 2) - 3) := by
  intro n hn
  refine ⟨allOnesWorst_378 n, allOnesWorst_1351 n, allOnesWorst_1447 n, ?_, ?_⟩
  · by_cases hlt : n < 5
    · simp only [hlt, ↓reduceIte]
      exact ⟨1447, by decide, 2 ^ n - 1, fits_all_ones n hn, (allOnesWorst_1447 n).1⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨378, by decide, 2 ^ n - 1, fits_all_ones n hn, (allOnesWorst_378 n).1⟩
  · intro k hk
    rcases hk with ⟨r, hr, input, hfits, hrun⟩
    obtain ⟨cert, hcert⟩ := rule_cert_exists hr
    exact checkCert_sound hcert hn hfits hrun

end V11Trees

theorem OMA.solution : type_of% @OMA.S_oeis_a393317.main :=
  V11Trees.main_proof
