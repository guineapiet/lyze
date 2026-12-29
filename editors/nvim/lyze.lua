return {
  cmd = { "lyze", "lsp" },
  filetypes = { "javascript", "javascriptreact", "html" },
  root_markers = { "jsconfig.json", "tsconfig.json", "package.json", ".git" },
  capabilities = {
    general = {
      positionEncodings = { "utf-16", "utf-8" },
    },
  },
}
