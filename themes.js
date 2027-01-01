// =========================================================================
// SEASONAL THEME ENGINE (Auto Seasonal vs. Classic Mode)
// =========================================================================
const ThemeEngine = (() => {
  const THEME_MODE_KEY = "poggle_theme_mode_v1";
  const SEASON_META = {
    newyear:      { icon: "🎆", label: "New Year",         meta: "#18347a", emojis: ["🎆", "🎇", "✨", "🥂", "🎉", "⭐", "🎊"], mode: "rise",  count: 10, garland: "newyear" },
    cny:          { icon: "🧧", label: "Chinese New Year", meta: "#e81c24", emojis: ["🧧", "🏮", "🐉", "🎆", "🪙", "✨"],       mode: "rise",  count: 10, garland: "cny" },
    spring:       { icon: "🌸", label: "Cherry Blossom",   meta: "#ff8fc2", emojis: ["🌸", "🌸", "💮", "🌷", "🦋", "✨"],       mode: "fall",  count: 10, garland: "" },
    easter:       { icon: "🐣", label: "Easter",           meta: "#7cd8ff", emojis: ["🐣", "🐰", "🥚", "🌷", "🌼", "✨"],       mode: "fall",  count: 10, garland: "easter" },
    wildflower:   { icon: "🌻", label: "Wildflower",       meta: "#4ce092", emojis: ["🌻", "🌺", "🌼", "🐝", "🦋", "✨"],       mode: "fall",  count: 10, garland: "" },
    summer:       { icon: "☀️", label: "Summer",           meta: "#32e2ff", emojis: ["☀️", "🫧", "🍉", "🍦", "🕶️", "✨"],       mode: "rise",  count: 9,  garland: "" },
    beach:        { icon: "🏖️", label: "Beach Vacation",   meta: "#22bfff", emojis: ["🌊", "🏖️", "🌴", "🐚", "🐠", "🫧"],       mode: "rise",  count: 10, garland: "" },
    fall:         { icon: "🍂", label: "Fall",             meta: "#ff7324", emojis: ["🍂", "🍁", "🌰", "🌾", "✨"],             mode: "fall",  count: 10, garland: "" },
    halloween:    { icon: "🎃", label: "Halloween",        meta: "#1f0a40", emojis: ["👻", "🦇", "🎃", "🌙", "✨"],             mode: "float", count: 9,  garland: "" },
    thanksgiving: { icon: "🦃", label: "Thanksgiving",     meta: "#f29d4b", emojis: ["🦃", "🥧", "🌽", "🍁", "🍂", "✨"],       mode: "fall",  count: 10, garland: "" },
    christmas:    { icon: "🎄", label: "Christmas",        meta: "#6ec8ff", emojis: ["❄️", "❅", "❆", "❄️", "⛄", "❄️", "✨", "🎄", "🎁"], mode: "fall", count: 10, garland: "xmas" },
    classic:      { icon: "🎨", label: "Classic",          meta: "#62d0ff", emojis: [],                                         mode: "fall",  count: 0,  garland: "" }
  };
  const THEME_CLASSES = ["theme-newyear", "theme-cny", "theme-spring", "theme-easter", "theme-wildflower", "theme-summer", "theme-beach", "theme-fall", "theme-halloween", "theme-thanksgiving", "theme-christmas"];

  let themeMode = "auto";
  try {
    if (localStorage.getItem(THEME_MODE_KEY) === "classic") themeMode = "classic";
  } catch (_) {}

  function getThemeMode() {
    return themeMode;
  }

  function setThemeMode(mode) {
    themeMode = mode === "classic" ? "classic" : "auto";
    try { localStorage.setItem(THEME_MODE_KEY, themeMode); } catch (_) {}
    applySeasonalTheme(true);
    if (typeof CloudBackup !== "undefined" && typeof CloudBackup.markDirty === "function") CloudBackup.markDirty("prefs");
  }

  function getSeasonalThemeForToday() {
    const m = new Date().getMonth(); // 0=Jan, 1=Feb, 2=Mar, 3=Apr, 4=May, 5=Jun, 6=Jul, 8=Sep, 9=Oct, 10=Nov, 11=Dec (7=Aug -> Classic)
    if (m === 0) return "newyear";
    if (m === 1) return "cny";
    if (m === 2) return "spring";
    if (m === 3) return "easter";
    if (m === 4) return "wildflower";
    if (m === 5) return "summer";
    if (m === 6) return "beach";
    if (m === 8) return "fall";
    if (m === 9) return "halloween";
    if (m === 10) return "thanksgiving";
    if (m === 11) return "christmas";
    return "classic";
  }

  function getActiveThemeId() {
    return themeMode === "classic" ? "classic" : getSeasonalThemeForToday();
  }

  function renderSeasonalWhimsy(activeId) {
    const decor = document.getElementById("seasonalDecor");
    const garland = document.getElementById("seasonalGarland");
    const lobbyBadge = document.getElementById("lobbySeasonEmoji");
    const cfg = SEASON_META[activeId] || SEASON_META.classic;

    if (lobbyBadge) {
      if (activeId !== "classic") {
        lobbyBadge.textContent = cfg.icon;
        lobbyBadge.classList.remove("hidden");
      } else {
        lobbyBadge.textContent = "";
        lobbyBadge.classList.add("hidden");
      }
    }

    if (decor) {
      if (!cfg.emojis || !cfg.emojis.length) {
        decor.innerHTML = "";
      } else {
        const items = [];
        for (let i = 0; i < cfg.count; i++) {
          const em = cfg.emojis[i % cfg.emojis.length];
          const leftPct = ((i * 19 + 5) % 94) + 2;
          const dur = (7.5 + (i % 6) * 1.6).toFixed(1);
          const delay = (-1 * ((i * 1.37) % 10)).toFixed(2);
          const sz = (15 + (i % 4) * 5) + "px";
          const topPct = cfg.mode === "float" ? `top:${10 + ((i * 17) % 78)}vh;` : "";
          const cls = cfg.mode === "rise" ? "seasonal-particle rise" : cfg.mode === "float" ? "seasonal-particle float" : "seasonal-particle";
          const posStyle = cfg.mode === "float" ? topPct : `left:${leftPct}%;`;
          items.push(`<span class="${cls}" style="${posStyle}--dur:${dur}s;--delay:${delay}s;--sz:${sz}">${em}</span>`);
        }
        decor.innerHTML = items.join("");
      }
    }

    if (garland) {
      if (cfg.garland === "xmas") {
        const bulbColors = [
          { bg: "#ff2a3c", glow: "0 0 8px #ff2a3c" },
          { bg: "#ffd700", glow: "0 0 8px #ffd700" },
          { bg: "#29e368", glow: "0 0 8px #29e368" },
          { bg: "#4dd2ff", glow: "0 0 8px #4dd2ff" }
        ];
        const bulbs = [];
        for (let i = 0; i < 10; i++) {
          const c = bulbColors[i % bulbColors.length];
          const bd = ((i % 4) * 0.38).toFixed(2);
          bulbs.push(`<span class="xmas-bulb" style="background:${c.bg};box-shadow:${c.glow};--bd:${bd}s"></span>`);
        }
        garland.innerHTML = `<div class="xmas-garland">${bulbs.join("")}</div>`;
      } else if (cfg.garland === "cny") {
        const lanterns = [];
        for (let i = 0; i < 10; i++) {
          const bd = ((i % 3) * 0.45).toFixed(2);
          lanterns.push(`<span class="cny-lantern" style="--bd:${bd}s"></span>`);
        }
        garland.innerHTML = `<div class="xmas-garland">${lanterns.join("")}</div>`;
      } else if (cfg.garland === "newyear") {
        const starColors = [
          { bg: "#ffe47a", glow: "drop-shadow(0 0 6px rgba(255, 224, 102, 0.9))" },
          { bg: "#fff8d6", glow: "drop-shadow(0 0 6px rgba(255, 248, 214, 0.85))" },
          { bg: "#7be3ff", glow: "drop-shadow(0 0 6px rgba(123, 227, 255, 0.85))" }
        ];
        const stars = [];
        for (let i = 0; i < 10; i++) {
          const c = starColors[i % starColors.length];
          const bd = ((i % 4) * 0.35).toFixed(2);
          stars.push(`<span class="ny-sparkle" style="--bd:${bd}s;filter:${c.glow}"><span class="ny-star" style="background:${c.bg}"></span></span>`);
        }
        garland.innerHTML = `<div class="xmas-garland ny-garland">${stars.join("")}</div>`;
      } else if (cfg.garland === "easter") {
        const eggColors = [
          { bg: "linear-gradient(180deg, #a7f3d0 0%, #34d399 100%)", glow: "0 0 6px rgba(110, 231, 183, 0.8)" },
          { bg: "linear-gradient(180deg, #fef08a 0%, #facc15 100%)", glow: "0 0 6px rgba(254, 240, 138, 0.85)" },
          { bg: "linear-gradient(180deg, #fbcfe8 0%, #f472b6 100%)", glow: "0 0 6px rgba(249, 168, 212, 0.8)" },
          { bg: "linear-gradient(180deg, #bae6fd 0%, #60a5fa 100%)", glow: "0 0 6px rgba(147, 197, 253, 0.8)" }
        ];
        const eggs = [];
        for (let i = 0; i < 10; i++) {
          const c = eggColors[i % eggColors.length];
          const bd = ((i % 4) * 0.36).toFixed(2);
          eggs.push(`<span class="easter-egg" style="background:${c.bg};box-shadow:${c.glow};--bd:${bd}s"></span>`);
        }
        garland.innerHTML = `<div class="xmas-garland">${eggs.join("")}</div>`;
      } else {
        garland.innerHTML = "";
      }
    }
  }

  function applySeasonalTheme(playFx = false) {
    const activeId = getActiveThemeId();
    THEME_CLASSES.forEach(c => document.body.classList.remove(c));
    if (activeId !== "classic") {
      document.body.classList.add("theme-" + activeId);
    }
    const cfg = SEASON_META[activeId] || SEASON_META.classic;
    const themeMeta = document.querySelector('meta[name="theme-color"]');
    if (themeMeta) themeMeta.setAttribute("content", cfg.meta);
    renderSeasonalWhimsy(activeId);
    if (playFx) {
      if (typeof AudioEngine !== "undefined") AudioEngine.tileSelect(3);
      if (typeof HapticsEngine !== "undefined") HapticsEngine.trigger("select");
    }
  }

  return {
    SEASON_META,
    THEME_CLASSES,
    getThemeMode,
    setThemeMode,
    getSeasonalThemeForToday,
    getActiveThemeId,
    renderSeasonalWhimsy,
    applySeasonalTheme
  };
})();
